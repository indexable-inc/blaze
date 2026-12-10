struct Counter {
    value: i64,
    step: i64,
}

impl Counter {
    fn new(start: i64, step: i64) -> Self {
        Self { value: start, step }
    }

    fn get(&self) -> i64 {
        self.value
    }

    fn tick(&mut self) {
        self.value += self.step;
    }

    fn add_scaled(&mut self, factor: i64) -> i64 {
        self.value += self.step * factor;
        self.value
    }
}

fn main() {
    let mut c: Counter = Counter::new(10, 3);
    c.tick();
    c.tick();
    let after_ticks: i64 = c.get();
    let final_val: i64 = c.add_scaled(4);

    let nums: [i64; 4] = [2, 4, 6, 8];
    let mut sum: i64 = 0;
    let mut i: usize = 0;
    while i < nums.len() {
        sum += nums[i];
        i += 1;
    }
    println!("ticks = {}, final = {}, sum = {}", after_ticks, final_val, sum);
}
