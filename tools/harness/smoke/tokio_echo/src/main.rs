use std::io;
use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader};
use tokio::net::{TcpListener, TcpStream};

/// Answers each line of each connection with `echo <line>`.
async fn serve(listener: TcpListener, clients: usize) -> io::Result<()> {
    let mut connections = tokio::task::JoinSet::new();
    for _ in 0..clients {
        let (socket, _) = listener.accept().await?;
        connections.spawn(async move {
            let (read, mut write) = socket.into_split();
            let mut lines = BufReader::new(read).lines();
            while let Some(line) = lines.next_line().await? {
                write.write_all(format!("echo {line}\n").as_bytes()).await?;
            }
            Ok::<(), io::Error>(())
        });
    }
    while let Some(result) = connections.join_next().await {
        result??;
    }
    Ok(())
}

/// What the server on localhost answers each of `clients` clients, in order.
async fn round_trip(clients: usize) -> io::Result<Vec<String>> {
    let listener = TcpListener::bind("127.0.0.1:0").await?;
    let addr = listener.local_addr()?;
    let tasks: Vec<_> = (0..clients)
        .map(|i| {
            tokio::spawn(async move {
                let stream = TcpStream::connect(addr).await?;
                let (read, mut write) = stream.into_split();
                write.write_all(format!("client {i}\n").as_bytes()).await?;
                write.shutdown().await?;
                BufReader::new(read).lines().next_line().await?
                    .ok_or_else(|| io::Error::new(io::ErrorKind::UnexpectedEof, "missing echo"))
            })
        })
        .collect();
    let receive = async {
        let mut answers = Vec::new();
        for task in tasks {
            answers.push(task.await??);
        }
        Ok::<_, io::Error>(answers)
    };
    let ((), answers) = tokio::try_join!(serve(listener, clients), receive)?;
    Ok(answers)
}

#[tokio::main(flavor = "multi_thread", worker_threads = 4)]
async fn main() -> io::Result<()> {
    for line in round_trip(4).await? {
        println!("{line}");
    }
    let named = tokio::task::spawn_blocking(|| std::thread::current().name().is_some()).await?;
    println!("blocking thread named {named}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test(flavor = "multi_thread")]
    async fn echoes() -> io::Result<()> {
        assert_eq!(round_trip(2).await?, ["echo client 0", "echo client 1"]);
        Ok(())
    }
}
