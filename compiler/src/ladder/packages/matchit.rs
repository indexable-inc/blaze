//! matchit = "=0.9.2"
fn main() {
    let mut r = matchit::Router::new();
    for (i, p) in ["/", "/users/{id}", "/users/me", "/users/{id}/posts/{post}", "/static/{*path}", "/a/{x}.json", "/{lang}/home", "/users/{name}", "/x/{*a}/b", "/esc/{{x}}", "/cmd/{tool}/", "/cmd/{tool}/{sub}"].into_iter().enumerate() { println!("{p} {:?}", r.insert(p, i).map_err(|e| e.to_string())); }
    for p in ["/", "/users/me", "/users/42", "/users/42/posts/7", "/static/", "/static/css/a.css", "/a/b.json", "/a/b.xml", "/en/home", "/nope", "/esc/{x}", "/cmd/go", "/cmd/go/", "/cmd/go/run", "", "/users/é"] {
        println!("{p} {:?}", r.at(p).map(|m| (*m.value, m.params.iter().map(|(a, b)| format!("{a}={b}")).collect::<Vec<_>>())).map_err(|e| e.to_string()));
    }
    println!("{:?} {:?} {}", r.remove("/users/{id}"), r.remove("/zzz"), r.at("/users/42").is_err()); *r.at_mut("/users/me").unwrap().value = 99; println!("{}", r.at("/users/me").unwrap().value);
}
