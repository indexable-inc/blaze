use blaze_live::{Live, Refresh};
use state::{Input, World};

pub struct Game {
    code: Live<fn(&mut World, Input)>,
    generation: u64,
    error: Option<String>,
    paused: bool,
}

impl Game {
    pub fn open() -> Result<Self, &'static str> {
        Ok(Self {
            code: Live::open("rules", "step").map_err(|_| "cannot load rules/step")?,
            generation: 1,
            error: None,
            paused: false,
        })
    }

    pub fn status(&self) -> String {
        let mut line = format!("gen {}", self.generation);
        if self.paused {
            line.push_str(" paused after panic");
        }
        if let Some(error) = &self.error {
            line.push(' ');
            line.push_str(error.lines().next().unwrap_or("build failed"));
        }
        line
    }

    pub fn frame(&mut self, world: &mut World, input: Input) -> bool {
        match self.code.refresh() {
            Refresh::Same => {}
            Refresh::New => {
                self.generation = self.generation.saturating_add(1);
                self.error = None;
                self.paused = false;
            }
            Refresh::Failed(message) => self.error = Some(message),
        }
        if self.paused {
            return false;
        }

        // Publish only a complete frame. A panic may leave any column half updated.
        let mut next = *world;
        let result: Result<(), _> = self.code.call((&mut next, input));
        if result.is_err() {
            self.paused = true;
            return false;
        }
        *world = next;
        true
    }
}
