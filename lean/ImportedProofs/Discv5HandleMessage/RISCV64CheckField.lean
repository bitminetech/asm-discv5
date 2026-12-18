import ImportedProofs.Discv5HandleMessage.RISCV64DecideRoot

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 475000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

variable {q kind w : Address}

def kindState (base q kind : Address) (s : Machine) :=
  checkKindState base q kind (missingIdState base q s)

def kindTrace (base q : Address) :=
  missingIdTrace base ++ checkKindTrace base q

theorem present_field (region : RegionReady p s base stop) (cur : s.regs.get? .PC = some (sitePC base 57))
    (result : s.regs.get? .x10 = some q) (present : q ≠ 0#64)
    (value : (ramView p s).read64 q = kind) (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t q) :
    BodyReplay base stop s (kindTrace base q) (kindState base q kind s) ∧
    Kept s (kindState base q kind s) ∧
    (kindState base q kind s).regs.get? .PC = some (sitePC base (nestedIdTarget kind)) := by
  obtain ⟨test,kt⟩ := missingId_run region cur result
  have valid : missingIdTarget q = 58 := by simp [missingIdTarget,missingIdJump,present]
  let t := missingIdState base q s
  have atKind : t.regs.get? .PC = some (sitePC base 58) := by
    rw [← valid]; exact read_put _ _ _
  have res : t.regs.get? .x10 = some q := by
    simp (disch := decide) only [t,missingIdState,branchState,read_put_other,result]
  have same : ramView p t = ramView p s := rfl
  rw [← same] at value
  have reg : RegionReady p t base stop := fun u k e => region u (kt.trans k) e
  obtain ⟨check,k,whereTo⟩ := checkKind_run reg atKind res value (fun u h e => read u (kt.trans h) e)
  exact ⟨test.append check,kt.trans k,whereTo⟩

theorem kind_facts (base q kind : Address) (s : Machine) :
    (kindState base q kind s).mem = s.mem ∧
      (kindState base q kind s).regs.get? .x21 = some q := by
  refine ⟨rfl,?_⟩
  simp (disch := decide) only [kindState,checkKindState,nestedIdState,branchState,read_put_other,
    advance_other,idKindState,idBaseState,advance_here]

theorem size_facts (base w : Address) (t : Machine) :
    (checkSizeState base w t).mem = t.mem ∧
      (checkSizeState base w t).regs.get? .x21 = t.regs.get? .x21 ∧
      (checkSizeState base w t).regs.get? .x18 = some w := by
  refine ⟨rfl,?_⟩
  simp (disch := decide) only [checkSizeState,longIdState,branchState,read_put_other,advance_other,
    idLengthState,advance_here,and_self]

theorem byte_field (region : RegionReady p s base stop) (cur : s.regs.get? .PC = some (sitePC base 57))
    (result : s.regs.get? .x10 = some q) (present : q ≠ 0#64)
    (byte : (ramView p s).read64 q = 1#64)
    (value : (ramView p s).read64 (q+16#64) = w)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t q)
    (size : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (q+16#64)) :
    ∃ u, BodyReplay base stop s (kindTrace base q ++ checkSizeTrace base q) u ∧
      Kept s u ∧ u.regs.get? .PC = some (sitePC base (longIdTarget w)) ∧
      u.mem = s.mem ∧ u.regs.get? .x21 = some q ∧ u.regs.get? .x18 = some w ∧
      u = checkSizeState base w (kindState base q 1#64 s) := by
  obtain ⟨a,k,pc⟩ := present_field region cur result present byte read
  let t := kindState base q 1#64 s
  obtain ⟨same,ptr⟩ := kind_facts base q 1#64 s
  rw [show nestedIdTarget 1#64 = 62 from rfl] at pc
  have reg : RegionReady p t base stop := fun u h e => region u (k.trans h) (e.trans same)
  have eq : ramView p t = ramView p s := by simp only [ramView,view,t,same]
  rw [← eq] at value
  obtain ⟨b,ku,done⟩ := checkSize_run reg pc ptr value (fun u h e => size u (k.trans h) (e.trans same))
  obtain ⟨saved,addr,len⟩ := size_facts base w t
  exact ⟨_,a.append b,k.trans ku,done,saved.trans same,addr.trans ptr,len,rfl⟩

end Discv5.HandleMessage.RISCV64
