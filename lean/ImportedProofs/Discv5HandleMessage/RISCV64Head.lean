import Proofs.Discv5HandleMessageRISCV64Dispatch
import ImportedProofs.Discv5HandleMessage.Ready
import ImportedProofs.Discv5PacketEncode.RISCV64Span

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

def headTrace (base : Address) (l : Layout) :=
  plainTrace base ++ (countTrace base l.plaintext.base ++ shortBodyTrace base)

def headState (base : Address) (l : Layout) (n : Nat) (s : Machine) :=
  let u := plainState base l.scratch.base s
  let t := countState base (BitVec.ofNat 64 n) u
  shortBodyState base (BitVec.ofNat 64 n) t

theorem head_run (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 14))
    (arg : s.regs.get? .x10 = some l.scratch.base)
    (h : Incoming l (ramView p s) plaintext offset)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.plaintext.base + 16#64)) :
    BodyReplay base stop s (headTrace base l)
      (headState base l plaintext.size s) ∧
    Kept s (headState base l plaintext.size s) ∧
      (headState base l plaintext.size s).regs.get? .PC = some (sitePC base (if plaintext.size < 2 then 95 else 21)) := by
  have narrow := h.bounds
  have dest : shortBodyTarget (BitVec.ofNat 64 plaintext.size) = (if plaintext.size < 2 then 95 else 21) := by
    simp only [shortBodyTarget,shortBodyJump,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show plaintext.size < 2^64 by omega)]
  have len := h.header.1
  rw [view_word] at len
  obtain ⟨a,ka⟩ := plain_run region pc arg
  let u := plainState base l.scratch.base s
  have ptr : u.regs.get? .x9 = some l.plaintext.base := advance_here _ _ _ _ (by decide)
  obtain ⟨b,kb⟩ := count_run (s := u) (p := p) (base := base) (stop := stop) (word := BitVec.ofNat 64 plaintext.size)
    (fun t k e => region t (ka.trans k) e) (read_put _ _ _) ptr
    (fun t k e => grant t (ka.trans k) e) len
  let t := countState base (BitVec.ofNat 64 plaintext.size) u
  have size : t.regs.get? .x18 = some (BitVec.ofNat 64 plaintext.size) := advance_here _ _ _ _ (by decide)
  obtain ⟨c,kc⟩ := shortBody_run (s := t) (p := p) (base := base) (stop := stop)
    (fun w k e => region w ((ka.trans kb).trans k) e) (read_put _ _ _) size
  rw [← dest]
  exact ⟨a.append (b.append c),(ka.trans kb).trans kc,read_put _ _ _⟩

end Discv5.HandleMessage.RISCV64
