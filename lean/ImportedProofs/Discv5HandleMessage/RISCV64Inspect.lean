import ImportedProofs.Discv5HandleMessage.RISCV64Root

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

def checkKindTrace (base q : Address) :=
  idBaseTrace base ++ idKindTrace base q ++ nestedIdTrace base

def checkKindState (base q kind : Address) (s : Machine) :=
  let u := idBaseState base q s
  let t := idKindState base kind u
  nestedIdState base kind t

theorem checkKind_run {q kind : Address} (region : RegionReady p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base 58))
    (arg : s.regs.get? .x10 = some q)
    (word : (ramView p s).read64 q = kind)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t q) :
    BodyReplay base stop s (checkKindTrace base q)
      (checkKindState base q kind s) ∧
    Kept s (checkKindState base q kind s) ∧
    (checkKindState base q kind s).regs.get? .PC = some (sitePC base (nestedIdTarget kind)) := by
  rw [view_word] at word
  obtain ⟨b,kb⟩ := idBase_run region pc arg
  let u := idBaseState base q s
  have regU : RegionReady p u base stop := fun z k e => region z (kb.trans k) e
  have ptr : u.regs.get? .x21 = some q := advance_here _ _ _ _ (by decide)
  obtain ⟨a,ka⟩ := idKind_run (word := kind) regU (read_put _ _ _) ptr
    (fun z k e => by rw [BitVec.add_zero]; exact read z (kb.trans k) e)
    (by rw [BitVec.add_zero]; exact word)
  let t := idKindState base kind u
  have regT : RegionReady p t base stop := fun z k e => regU z (ka.trans k) e
  have value : t.regs.get? .x5 = some kind := advance_here _ _ _ _ (by decide)
  obtain ⟨c,kc⟩ := nestedId_run regT (read_put _ _ _) value
  exact ⟨(b.append a).append c,(kb.trans ka).trans kc,read_put _ _ _⟩

def checkSizeTrace (base q : Address) :=
  idLengthTrace base q ++ longIdTrace base

def checkSizeState (base length : Address) (s : Machine) :=
  let t := idLengthState base length s
  longIdState base length t

theorem checkSize_run {q length : Address} (region : RegionReady p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base 62))
    (arg : s.regs.get? .x21 = some q)
    (word : (ramView p s).read64 (q + 16#64) = length)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (q + 16#64)) :
    BodyReplay base stop s (checkSizeTrace base q)
      (checkSizeState base length s) ∧
    Kept s (checkSizeState base length s) ∧
    (checkSizeState base length s).regs.get? .PC = some (sitePC base (longIdTarget length)) := by
  rw [view_word] at word
  obtain ⟨a,ka⟩ := idLength_run region pc arg read word
  let t := idLengthState base length s
  have regT : RegionReady p t base stop := fun z k e => region z (ka.trans k) e
  have value : t.regs.get? .x18 = some length := advance_here _ _ _ _ (by decide)
  obtain ⟨c,kc⟩ := longId_run regT (read_put _ _ _) value
  exact ⟨a.append c,ka.trans kc,read_put _ _ _⟩

end Discv5.HandleMessage.RISCV64
