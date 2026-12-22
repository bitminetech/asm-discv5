import Models.Discv5StepImage

namespace Discv5.Step

/-- At a call instruction the caller retains its frame and borrows the
    remainder of the stack until the child returns. Each peak includes
    the incoming return slot on x86-64. -/
structure StackProfile where
  retained : Nat
  child : Edge → Nat
  limit : Nat

def StackProfile.fits (p : StackProfile) :=
  p.limit ≤ 16384 ∧ p.retained ≤ p.limit ∧
  (∀ e, p.retained + p.child e ≤ p.limit) ∧ p.retained + p.child .datagram = p.limit

def StackProfile.calls (p : StackProfile) := edges.map fun e => (p.retained,p.child e)

theorem StackProfile.fits.inside {p : StackProfile} (h : p.fits) (top : Nat)
    (room : p.limit ≤ top) (e : Edge) {offset : Nat} (used : offset < p.child e) :
    top - p.limit ≤ top - p.retained - (offset+1) ∧
    top - p.retained - (offset+1) < top - p.retained := by
  have := h.2.2.1 e
  omega

namespace ARM64

def stackProfile : StackProfile where
  retained := 96
  child
    | .ownedKey => 96
    | .reseed => 608
    | .datagram => 4752
    | .addNode => 2064
    | .lookup => 4368
    | .change => 4336
    | .timers => 4464
    | .wakeup => 192
  limit := 4848

theorem stack_fits : stackProfile.fits := by
  refine ⟨by decide,by decide,?_,by decide⟩
  intro e
  cases e <;> decide

end ARM64

namespace X86_64

def stackProfile : StackProfile where
  retained := 80
  child
    | .ownedKey => 72
    | .reseed => 672
    | .datagram => 4536
    | .addNode => 1992
    | .lookup => 4264
    | .change => 4232
    | .timers => 4328
    | .wakeup => 136
  limit := 4616

theorem stack_fits : stackProfile.fits := by
  refine ⟨by decide,by decide,?_,by decide⟩
  intro e
  cases e <;> decide

end X86_64

namespace RISCV64

def stackProfile : StackProfile where
  retained := 112
  child
    | .ownedKey => 112
    | .reseed => 688
    | .datagram => 4960
    | .addNode => 2176
    | .lookup => 4512
    | .change => 4448
    | .timers => 4624
    | .wakeup => 224
  limit := 5072

theorem stack_fits : stackProfile.fits := by
  refine ⟨by decide,by decide,?_,by decide⟩
  intro e
  cases e <;> decide

end RISCV64

end Discv5.Step
