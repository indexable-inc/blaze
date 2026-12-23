use super::*;
use core::future::Future;
use core::pin::{Pin, pin};
use core::task::Context;

fn poll<F: Future>(future: Pin<&mut F>) -> Poll<F::Output> {
    future.poll(&mut Context::from_waker(Waker::noop()))
}

#[test]
fn watch_coalesces_and_delivers_last_change_before_close() {
    let (tx, mut rx) = watch::channel(0);
    assert!(poll(pin!(rx.changed())).is_pending());
    tx.send_modify(|n| *n += 1);
    assert_eq!(tx.send_replace(2), 1);
    let mut late = tx.subscribe();
    let mut copy = rx.clone();
    drop(tx);
    assert!(matches!(poll(pin!(late.changed())), Poll::Ready(Err(watch::Closed))));
    assert!(matches!(poll(pin!(copy.changed())), Poll::Ready(Ok(()))));
    assert_eq!(*copy.borrow_and_update(), 2);
    assert!(matches!(poll(pin!(rx.wait_for(|v| *v == 2))), Poll::Ready(Ok(_))));
    assert!(matches!(poll(pin!(rx.changed())), Poll::Ready(Err(watch::Closed))));
}

#[test]
fn lag_belongs_to_one_cursor() {
    use broadcast::error::RecvError;
    let (tx, mut slow) = broadcast::channel(2);
    let mut fast = tx.subscribe();
    for i in 0..5 {
        assert_eq!(tx.send(i), Ok(2));
        assert_eq!(fast.try_recv(), Ok(i));
    }
    drop(fast);
    let mut late = tx.subscribe();
    drop(tx);
    assert_eq!(poll(pin!(late.recv())), Poll::Ready(Err(RecvError::Closed)));
    assert_eq!(poll(pin!(slow.recv())), Poll::Ready(Err(RecvError::Lagged(3))));
    assert_eq!(slow.try_recv(), Ok(3));
    assert_eq!(slow.try_recv(), Ok(4));
    assert_eq!(poll(pin!(slow.recv())), Poll::Ready(Err(RecvError::Closed)));
}

#[test]
fn reservations_bound_reads_and_return_capacity_on_cancellation() {
    use mpsc::error::TrySendError;
    let (tx, mut rx) = mpsc::channel(1);
    let Poll::Ready(Ok(slot)) = poll(pin!(tx.reserve())) else { panic!() };
    assert_eq!(tx.try_send(3), Err(TrySendError::Full(3)));
    assert!(poll(pin!(tx.reserve())).is_pending());
    drop(slot);
    let Poll::Ready(Ok(slot)) = poll(pin!(tx.reserve())) else { panic!() };
    slot.send(4);
    assert_eq!(poll(pin!(rx.recv())), Poll::Ready(Some(4)));
    assert_eq!(tx.blocking_send(5), Ok(()));
    drop(rx);
    assert_eq!(tx.try_send(6), Err(TrySendError::Closed(6)));
    assert_eq!(tx.blocking_send(7), Err(7));
}

#[test]
fn last_sender_wakes_parked_consumer() {
    struct Count(AtomicUsize);
    impl std::task::Wake for Count {
        fn wake(self: Arc<Self>) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }
    let count = Arc::new(Count(AtomicUsize::new(0)));
    let waker = Waker::from(count.clone());
    let (tx, mut rx) = mpsc::channel::<u8>(1);
    {
        let mut cancelled = pin!(rx.recv());
        assert!(cancelled.as_mut().poll(&mut Context::from_waker(&waker)).is_pending());
    }
    assert_eq!(tx.try_send(42), Ok(()));
    assert_eq!(count.0.load(Ordering::Relaxed), 0);
    assert_eq!(poll(pin!(rx.recv())), Poll::Ready(Some(42)));
    let mut read = pin!(rx.recv());
    assert!(read.as_mut().poll(&mut Context::from_waker(&waker)).is_pending());
    drop(tx.clone());
    assert_eq!(count.0.load(Ordering::Relaxed), 0);
    drop(tx);
    assert_eq!(count.0.load(Ordering::Relaxed), 1);
    assert_eq!(poll(read), Poll::Ready(None));
}

#[test]
fn permit_lifetime_bounds_concurrency() {
    let semaphore = Arc::new(Semaphore::new(1));
    let permit = semaphore.clone().try_acquire_owned().unwrap();
    assert!(semaphore.clone().try_acquire_owned().is_err());
    drop(permit);
    assert!(semaphore.try_acquire_owned().is_ok());
}
