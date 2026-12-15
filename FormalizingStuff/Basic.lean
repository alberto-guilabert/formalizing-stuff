module

public import Mathlib.Data.Nat.Basic

namespace FormalizingStuff

example (m n : ℕ) : m + n = n + m := Nat.add_comm m n

end FormalizingStuff
