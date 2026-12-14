import ImportedProofs.Discv5ChallengeNew.RISCV64.Completion
import ImportedProofs.Discv5ChallengeNewReference

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Baseline (Requirements Equal)
open Discv5.Reseed.RISCV64 (NativeABI NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

/-- The six protocol bytes are addressed relative to the relaxed entry. -/
def expectedProtocol : Int × List UInt8 :=
  (-0x1308, Image.protocol.map UInt8.ofBitVec)

/-- Linux RV64GC, LP64D. Context supplies the two linked images' deployment
conditions, exclusive borrows and the Sail user-mode platform. The environment
keeps the mapping and borrowed memory stable and grants progress between
retirements. A peer may update ordinary memory outside these loans.
The external caller keeps the stack and volatile registers private. Addresses,
occupancy and first match are public. Costs are functions of the architectural
observations and step count under a fixed deployment with operand-independent
instruction costs. No physical timing claim is made outside that model. -/
def requirements : Requirements where
  image := Discv5.ChallengeNew.RISCV64.image.map UInt8.ofBitVec
  reference := (∀ i, packetBytes (packet i) = .ok (reference i).clear) ∧
    ∀ layout ordinary p copy store linked s m (plan : Timeline layout ordinary) n code,
      Context layout ordinary p copy store linked s m → CompletedCall plan s m n code →
      functional p m n ∧ (reference (input p m)).clear.length = 63
  abi := ∀ layout ordinary p copy store linked s m (plan : Timeline layout ordinary) n code,
    Context layout ordinary p copy store linked s m → CompletedCall plan s m n code →
    NativeABI m n ∧ SystemRegistersAgree m n
  memorySafety := (∀ layout ordinary p copy store linked s m (plan : Timeline layout ordinary) n code,
      Context layout ordinary p copy store linked s m → CompletedCall plan s m n code →
      RAMFrame (changeable plan code.length) m n ∧ RAMFrame ordinary m n ∧
      (∃ t, Nonempty (Recording plan p copy store linked s m n code t)) ∧
      ∀ t (r : Recording plan p copy store linked s m n code t), Safe r) ∧
    ∀ layout ordinary p copy store linked s m n code,
      Context layout ordinary p copy store linked s m →
      CompletedCall (layout := layout) (ordinary := ordinary) (fun _ => none) s m n code →
      RAMFrame layout.owned m n
  termination := ∀ layout ordinary p copy store linked s m (plan : Timeline layout ordinary),
    Context layout ordinary p copy store linked s m →
    (∃ n code, CompletedCall plan s m n code ∧ code.length ≤ budget ∧
      ∀ other more, CompletedCall plan s m other more → code = more ∧ n = other) ∧
    ∀ n code, Actual plan (s.reg 1) 0 m code n → code.length ≤ budget
  concurrency := ∀ layout ordinary p copy store linked s m (plan : Timeline layout ordinary),
    Context layout ordinary p copy store linked s m →
    ∃ n code, CompletedCall plan s m n code ∧ functional p m n ∧ NativeABI m n ∧
      RAMFrame (changeable plan code.length) m n ∧ ∃ obs, Observed plan p copy store linked s m n code obs
  publicTrace := ∀ layout ordinary p copy store linked s t m n (left right : Timeline layout ordinary)
      a b x y u v, Context layout ordinary p copy store linked s m →
    Context layout ordinary p copy store linked t n → SamePublic s t →
    Observed left p copy store linked s m a x u → Observed right p copy store linked t n b y v →
    u = v ∧ x.length = y.length
  disclosure := (∀ layout ordinary p copy store linked s m (plan : Timeline layout ordinary) n code,
      Context layout ordinary p copy store linked s m → CompletedCall plan s m n code →
      (view p n).byteAt (challenge m + 135#64) = (view p m).byteAt (challenge m + 135#64)) ∧
    ∀ layout ordinary p copy store linked s t m n (left right : Timeline layout ordinary) a b x y,
      Context layout ordinary p copy store linked s m → Context layout ordinary p copy store linked t n →
      SameDisclosedFields (input p m) (input p n) →
      CompletedCall left s m a x → CompletedCall right t n b y → Disclosed p m n a b
  timing := ∀ (cost : Observation → Nat → Nat) layout ordinary p copy store linked s t m n
      (left right : Timeline layout ordinary) a b x y u v, Context layout ordinary p copy store linked s m →
    Context layout ordinary p copy store linked t n → SamePublic s t →
    Observed left p copy store linked s m a x u → Observed right p copy store linked t n b y v →
    cost u x.length = cost v y.length
  effects := ∀ layout ordinary p copy store linked s m (plan : Timeline layout ordinary) n code,
    Context layout ordinary p copy store linked s m → CompletedCall plan s m n code →
    NativeEffects m n ∧ ExecutionAt plan (s.reg 1) 0 m code n

end Discv5.ChallengeNew.RISCV64
