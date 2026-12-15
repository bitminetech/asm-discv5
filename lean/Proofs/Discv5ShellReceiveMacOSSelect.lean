import Proofs.Discv5ShellReceiveMacOSReference

namespace Discv5.ShellReceive.MacOS
open Discv5.ShellReceive (validError)

def selectWords (socket queue : Nat) : Nat := max socket queue / 32 + 1
def selectWidth (socket queue : Nat) : Nat := max socket queue + 1

/-- A live XNU descriptor is less than its signed-int descriptor table size.
The computed set covers both descriptor bits, including when they share a word. -/
theorem select_bounds {socket queue tableSize : Nat}
    (socketLive : socket < tableSize) (queueLive : queue < tableSize)
    (tableFits : tableSize < 2^31) :
    selectWidth socket queue ≤ tableSize ∧ selectWidth socket queue < 2^31 ∧
    socket / 32 < selectWords socket queue ∧ queue / 32 < selectWords socket queue ∧
    4 * selectWords socket queue ≤ 2^28 := by
  have hs : socket ≤ max socket queue := Nat.le_max_left ..
  have hq : queue ≤ max socket queue := Nat.le_max_right ..
  have upper : max socket queue < tableSize := by omega
  have bounded : selectWords socket queue ≤ 2^26 := by
    unfold selectWords
    omega
  unfold selectWidth
  refine ⟨by omega, by omega, ?_, ?_, by omega⟩
  · exact Nat.lt_succ_of_le (Nat.div_le_div_right hs)
  · exact Nat.lt_succ_of_le (Nat.div_le_div_right hq)

/-- XNU clamps nd to fd_nfiles and uses quotient plus a remainder test
for howmany. With two live descriptors the clamp preserves the supplied
width, and the kernel's read set uses exactly the allocated bytes. -/
theorem select_copy_extent {socket queue tableSize : Nat}
    (socketLive : socket < tableSize) (queueLive : queue < tableSize)
    (tableFits : tableSize < 2^31) :
    let nd := min (selectWidth socket queue) tableSize
    let kernelWords := nd / 32 + (if nd % 32 = 0 then 0 else 1)
    nd = selectWidth socket queue ∧ kernelWords = selectWords socket queue ∧
      2 * (3 * (4 * kernelWords)) < 2^31 := by
  obtain ⟨width, _, _, _, capacity⟩ := select_bounds socketLive queueLive tableFits
  dsimp only
  rw [Nat.min_eq_left width]
  have round : selectWidth socket queue / 32 +
      (if selectWidth socket queue % 32 = 0 then 0 else 1) = selectWords socket queue := by
    unfold selectWidth selectWords
    split <;> omega
  exact ⟨rfl, round, by rw [round]; omega⟩

theorem word_coordinates {a b : Nat} : (a / 32 = b / 32 ∧ a % 32 = b % 32) ↔ a = b := by
  constructor
  · rintro ⟨words, bits⟩
    omega
  · rintro rfl
    exact ⟨rfl, rfl⟩

inductive TimedResult (due origin : Nat) where
  | error (errno : UInt32) (positive : validError .macos errno)
  | receive
  | elapsed (serviceTick : Nat) (ordered : origin ≤ serviceTick)
      (activated : due ≤ serviceTick % MacOSAbsoluteClock.modulus)
  | pending
  | canceled

inductive PairInterest (due origin : Nat) where
  | socket (socketFlags : UInt16) (nonzero : socketFlags ≠ 0) (queueFlags : UInt16)
  | timer (serviceTick : Nat) (ordered : origin ≤ serviceTick)
      (activated : due ≤ serviceTick % MacOSAbsoluteClock.modulus)
  | fallback (queueFlags : UInt16) (notInput : queueFlags ≠ 1)
  | nativeError (errno : UInt32) (positive : validError .macos errno)
  | pending
  | canceled

/-- Both waits give socket readiness precedence. A poll error encoded in timer
revents reaches the cancellable select boundary independently of the timer. -/
def afterPair {due origin : Nat} (poll : PairInterest due origin)
    (selected : TimedResult due origin) : TimedResult due origin :=
  match poll with
  | .socket .. => .receive
  | .timer tick ordered activated => .elapsed tick ordered activated
  | .fallback .. => selected
  | .nativeError errno positive => .error errno positive
  | .pending => .pending
  | .canceled => .canceled

theorem socket_priority {due origin : Nat} (flags queueFlags : UInt16) (nonzero : flags ≠ 0)
    (selected : TimedResult due origin) :
    afterPair (.socket flags nonzero queueFlags) selected = .receive := rfl

theorem fallback_uses_select {due origin : Nat} (queueFlags : UInt16)
    (bad : queueFlags ≠ 1) (selected : TimedResult due origin) :
    afterPair (.fallback queueFlags bad) selected = selected := rfl

end Discv5.ShellReceive.MacOS
