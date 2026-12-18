import ImportedProofs.Discv5HandleMessage.RISCV64CheckField

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 620000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

open EthLib.Serialization.Rlp (Item)
variable {fields : List Item} {outcome : Decision}

def fieldTrace (base q : Address) :=
  kindTrace base q ++ checkSizeTrace base q

private theorem long_choice (w : Address) (long : 8 < w.toNat) :
    longIdTarget w = 95 := by simp [longIdTarget,longIdJump,long]

private theorem short_choice (w : Address) (short : w.toNat ≤ 8) :
    longIdTarget w = 65 := by simp [longIdTarget,longIdJump,Nat.not_lt.mpr short]

theorem decide_field (region : RegionReady p s base stop) (cur : s.regs.get? .PC = some (sitePC base 57))
    (result : s.regs.get? .x10 = some (firstField l fields))
    (choice : FieldPath l (ramView p s) body tag fields outcome)
    (read : (firstField l fields) ≠ 0#64 → ∀ t, Kept s t → t.mem = s.mem → WordRead p t (firstField l fields))
    (size : (firstField l fields) ≠ 0#64 → ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((firstField l fields)+16#64)) :
    ∃ t xs, BodyReplay base stop s xs t ∧ xs.length ≤ 8 ∧
      Kept s t ∧ t.mem = s.mem ∧
      (t = missingIdState base (firstField l fields) s ∨ t = kindState base (firstField l fields) 2#64 s ∨
        t = checkSizeState base (OnPong.width (ramView p s) (firstField l fields))
          (kindState base (firstField l fields) 1#64 s)) ∧
      ((t.regs.get? .PC = some (sitePC base 95) ∧
        ((outcome = .missing ∧ xs = missingIdTrace base) ∨
         (outcome = .nested ∧ xs = kindTrace base (firstField l fields)) ∨
         (outcome = .oversized ∧ xs = fieldTrace base (firstField l fields)))) ∨
       (t.regs.get? .PC = some (sitePC base 65) ∧ xs = fieldTrace base (firstField l fields) ∧
        ∃ id rest, fields = .bytes id :: rest ∧ outcome = .identified id rest (handler tag) ∧
          Identifier l (ramView p t) (firstField l fields) body id ∧ id.size ≤ 8 ∧
          t.regs.get? .x21 = some (firstField l fields) ∧
          t.regs.get? .x18 = some (BitVec.ofNat 64 id.size))) := by
  cases choice with
  | missing empty =>
    obtain ⟨test,kept⟩ := missingId_run region cur result
    have loc : missingIdTarget (firstField l []) = 95 := by rw [empty]; rfl
    have pc : (missingIdState base (firstField l []) s).regs.get? .PC = some (sitePC base 95) := by
      rw [← loc]; exact read_put _ _ _
    exact ⟨_,_,test,by change 1 ≤ 8; decide,kept,rfl,.inl rfl,.inl ⟨pc,.inl ⟨rfl,rfl⟩⟩⟩
  | nested ys rest present kind =>
    obtain ⟨run,kept,pc⟩ := present_field region cur result present kind (read present)
    rw [show nestedIdTarget 2#64 = 95 from rfl] at pc
    have frame := (kind_facts base (firstField l (.list ys :: rest)) 2#64 s).1
    exact ⟨_,_,run,by change 5 ≤ 8; decide,kept,frame,.inr (.inl rfl),.inl ⟨pc,.inr (.inl ⟨rfl,rfl⟩)⟩⟩
  | oversized id rest present data long =>
    obtain ⟨t,run,kept,pc,frame,_,_,state⟩ :=
      byte_field (w := OnPong.width (ramView p s) (firstField l (.bytes id :: rest)))
        region cur result present data.kind rfl (read present) (size present)
    rw [long_choice _ long] at pc
    exact ⟨t,_,run,by change 8 ≤ 8; decide,kept,frame,.inr (.inr state),.inl ⟨pc,.inr (.inr ⟨rfl,rfl⟩)⟩⟩
  | copy id rest present data short =>
    obtain ⟨t,run,kept,pc,frame,q,len,state⟩ :=
      byte_field (w := OnPong.width (ramView p s) (firstField l (.bytes id :: rest)))
        region cur result present data.kind rfl (read present) (size present)
    rw [short_choice _ short] at pc
    rw [data.size] at len
    rw [data.length] at short
    refine ⟨t,_,run,by change 8 ≤ 8; decide,kept,frame,.inr (.inr state),
      .inr ⟨pc,rfl,id,rest,rfl,rfl,?_,short,q,len⟩⟩
    have eq : ramView p t = ramView p s := by simp only [ramView,view,frame]
    rw [eq]
    exact data

end Discv5.HandleMessage.RISCV64
