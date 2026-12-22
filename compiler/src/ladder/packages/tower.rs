//! tower = { version = "=0.5.2", default-features = false, features = ["util", "timeout", "limit", "retry", "buffer", "load-shed", "filter", "steer"] }
//! tokio = { version = "=1.47.1", default-features = false, features = ["rt", "sync", "time"] }
use std::{
    convert::Infallible,
    future::{Ready, ready},
    task::{Context, Poll},
    time::Duration,
};
use tower::{BoxError, Layer, Service, ServiceBuilder, ServiceExt, retry::Policy, service_fn, steer::Steer, util::BoxService};

struct Tag<S>(S, &'static str);
impl<S: Service<String>> Service<String> for Tag<S> {
    type Response = S::Response;
    type Error = S::Error;
    type Future = S::Future;
    fn poll_ready(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), S::Error>> {
        self.0.poll_ready(cx)
    }
    fn call(&mut self, x: String) -> S::Future {
        self.0.call(format!("{}<{x}>", self.1))
    }
}
#[derive(Clone)]
struct TagLayer(&'static str);
impl<S> Layer<S> for TagLayer {
    type Service = Tag<S>;
    fn layer(&self, s: S) -> Tag<S> {
        Tag(s, self.0)
    }
}

#[derive(Clone)]
struct Attempts(u32);
impl Policy<u32, u32, BoxError> for Attempts {
    type Future = Ready<()>;
    fn retry(&mut self, req: &mut u32, result: &mut Result<u32, BoxError>) -> Option<Ready<()>> {
        if result.is_ok() || self.0 == 0 {
            return None;
        }
        self.0 -= 1;
        *req += 1;
        Some(ready(()))
    }
    fn clone_request(&mut self, req: &u32) -> Option<u32> {
        Some(*req)
    }
}

async fn echo(x: String) -> Result<String, Infallible> {
    tokio::task::yield_now().await;
    Ok(x)
}

async fn work() {
    let mut s = ServiceBuilder::new().layer(TagLayer("outer")).layer(TagLayer("inner")).service(service_fn(echo));
    println!("{:?}", s.ready().await.unwrap().call("x".into()).await);
    let s = ServiceBuilder::new().map_request(|n: u32| n.to_string()).map_response(|s: String| s.len()).layer(TagLayer("n")).service_fn(echo);
    println!("{:?}", s.oneshot(12345).await);

    let odd = service_fn(|n: u32| async move { if n % 4 == 0 { Ok(n) } else { Err(BoxError::from(format!("{n} is no good"))) } });
    println!("{:?}", ServiceBuilder::new().retry(Attempts(3)).service(odd).oneshot(5).await);
    println!("{:?}", ServiceBuilder::new().retry(Attempts(1)).service(odd).oneshot(5).await.map_err(|e| e.to_string()));

    let slow = service_fn(|ms: u64| async move {
        tokio::time::sleep(Duration::from_millis(ms)).await;
        Ok::<_, BoxError>(ms)
    });
    let mut slow = ServiceBuilder::new().timeout(Duration::from_millis(40)).service(slow);
    println!("{:?}", slow.ready().await.unwrap().call(1).await);
    println!("{:?}", slow.ready().await.unwrap().call(4000).await.map_err(|e| e.is::<tower::timeout::error::Elapsed>()));

    let shared = ServiceBuilder::new().buffer(4).concurrency_limit(2).service(service_fn(|x: u32| async move {
        tokio::task::yield_now().await;
        Ok::<_, BoxError>(x * x)
    }));
    let tasks: Vec<_> = (1..=8).map(|i| tokio::spawn(shared.clone().oneshot(i))).collect();
    let mut sum = 0;
    for t in tasks {
        sum += t.await.unwrap().unwrap();
    }
    println!("{sum}");

    let even = BoxService::new(service_fn(|x: u32| async move { Ok::<_, BoxError>(format!("even {x}")) }));
    let other = BoxService::new(service_fn(|x: u32| async move { Ok(format!("odd {x}")) }));
    let mut steer = Steer::new([even, other], |x: &u32, _: &[_]| *x as usize % 2);
    for x in 7..9 {
        println!("{:?}", steer.ready().await.unwrap().call(x).await);
    }
    let picky = ServiceBuilder::new().filter(|x: u32| if x > 3 { Ok(x) } else { Err(BoxError::from("too small")) }).service(service_fn(|x: u32| ready(Ok::<_, BoxError>(x + 1))));
    println!("{:?} {:?}", picky.clone().oneshot(4).await, picky.oneshot(3).await);
    let all = service_fn(|x: u8| ready(Ok::<_, Infallible>(x * 2))).and_then(|x| ready(Ok(x + 1))).then(|r: Result<u8, Infallible>| async move { r.map(|x| [x; 2]) });
    println!("{:?}", all.oneshot(20).await);
}

fn main() {
    tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap().block_on(work());
}
