import Proofs.Discv5ShellReceiveRISCV64LinuxGrants
import Proofs.Discv5ShellNowLinuxRISCV64Trap

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc userEnvCall user_trap)

set_option maxHeartbeats 1500000

def Outside (place : Placement) (allowed : Address → Prop) (before after : RAM) : Prop :=
  ∀ physical, (∀ addr, allowed addr → place.backing addr ≠ physical) →
    after[physical.toNat]? = before[physical.toNat]?

theorem Outside.refl (place : Placement) (allowed : Address → Prop) (m : RAM) :
    Outside place allowed m m := fun _ _ => rfl

theorem Outside.trans {place : Placement} {allowed : Address → Prop} {a b c : RAM}
    (first : Outside place allowed a b) (second : Outside place allowed b c) :
    Outside place allowed a c := fun p disjoint => (second p disjoint).trans (first p disjoint)

theorem Outside.poke {place : Placement} {allowed : Address → Prop} {a : Address}
    (permit : allowed a) (m : RAM) (b : BitVec 8) :
    Outside place allowed m (storeByte place m a b) := by
  intro physical disjoint
  have away := disjoint a permit
  have dif : (place.backing a).toNat ≠ physical.toNat := fun equal => away (BitVec.eq_of_toNat_eq equal)
  change (m.insert (place.backing a).toNat b)[physical.toNat]? = _
  rw [Std.ExtHashMap.getElem?_insert, if_neg (fun h => dif (beq_iff_eq.mp h))]

theorem Outside.fold {place : Placement} {allowed : Address → Prop} {α : Type}
    (xs : List α) (address : α → Address) (byte : α → BitVec 8)
    (permit : ∀ item ∈ xs, allowed (address item)) (m : RAM) :
    Outside place allowed m (xs.foldl (fun mem i => storeByte place mem (address i) (byte i)) m) := by
  induction xs generalizing m with
  | nil => exact Outside.refl _ _ _
  | cons i rest ih =>
    exact (Outside.poke (permit i (List.mem_cons_self ..)) m (byte i)).trans
      (ih (fun j member => permit j (List.mem_cons_of_mem i member)) _)

theorem Outside.storeWord {place : Placement} {allowed : Address → Prop} {a : Address} {n : Nat}
    (permit : ∀ i < n, allowed (a + BitVec.ofNat 64 i)) (m : RAM) (word : BitVec (8 * n)) :
    Outside place allowed m (storeWord place m a n word) :=
  Outside.fold _ _ _ (fun _ member => permit _ (List.mem_range.mp member)) m

theorem Outside.storePartial {place : Placement} {allowed : Address → Prop} {a : Address} {n : Nat}
    (permit : ∀ i < n, allowed (a + BitVec.ofNat 64 i)) (m : RAM) (words : List (Fin n × UInt8)) :
    Outside place allowed m (storePartial place m a words) :=
  Outside.fold _ _ _ (fun i _ => permit i.1.val i.1.isLt) m

def InSpan (address : Address) (width : Nat) (v : Address) : Prop :=
  ∃ i < width, v = address + BitVec.ofNat 64 i

def PollWrites (call : PollCall) (v : Address) : Prop :=
  InSpan (call.fds + 6) 2 v ∨ (call.timeout ≠ 0 ∧ InSpan call.timeout 16 v)

def ReceiveWrites (call : ReceiveCall) (v : Address) : Prop :=
  InSpan call.buffer packetCapacity v ∨ InSpan call.sender senderCapacity v ∨ InSpan call.lengthWord 4 v

private theorem pollOutsideRaw (place : Placement) (call : PollCall) (memory : RAM)
    (flags : Option (BitVec 16)) (remaining : Option (Address × Address)) :
    let base := flags.elim memory (fun bits => storeWord place memory (call.fds + 6) 2 bits)
    Outside place (PollWrites call) memory
      (if call.timeout = 0 then base else remaining.elim base fun (sec, ns) =>
        storeWord place (storeWord place base call.timeout 8 sec) (call.timeout + 8) 8 ns) := by
  let base := flags.elim memory (fun bits => storeWord place memory (call.fds + 6) 2 bits)
  change Outside place (PollWrites call) memory
    (if call.timeout = 0 then base else remaining.elim base fun (sec, ns) =>
      storeWord place (storeWord place base call.timeout 8 sec) (call.timeout + 8) 8 ns)
  have revents : Outside place (PollWrites call) memory base := by
    unfold base
    cases flags with
    | none => exact Outside.refl _ _ _
    | some bits =>
      exact Outside.storeWord (a := call.fds + 6) (n := 2)
        (fun i hi => Or.inl ⟨i, hi, rfl⟩) memory bits
  by_cases timer : call.timeout = 0
  · simpa only [timer, if_true] using revents
  rw [if_neg timer]
  cases remaining with
  | none => exact revents
  | some time =>
    obtain ⟨sec, ns⟩ := time
    apply revents.trans
    apply Outside.trans (Outside.storeWord (a := call.timeout) (n := 8) (m := base) (word := sec) ?_)
      (Outside.storeWord (a := call.timeout + 8) (n := 8) (m := storeWord place base call.timeout 8 sec) (word := ns) ?_ )
    · intro i hi
      have fits : i < 16 := by omega
      exact Or.inr ⟨timer, i, fits, rfl⟩
    · intro i hi
      have fits : 8 + i < 16 := by omega
      refine Or.inr ⟨timer, (8 + i), fits, ?_⟩
      exact address_offset call.timeout 8 i

theorem pollOutside (place : Placement) (s : Machine) (c : PollCompletion) :
    Outside place (PollWrites (pollCall place s)) s.mem (pollMemory place s c) :=
  pollOutsideRaw place (pollCall place s) s.mem c.revents c.residual

theorem receiveOutside (place : Placement) (s : Machine) (c : ReceiveCompletion) :
    Outside place (ReceiveWrites (receiveCall place s)) s.mem (receiveMemory place s c) := by
  let call := receiveCall place s
  let payload := match c.reply with
    | .transferred dg => ((dg.bytes.take packetCapacity).zipIdx).foldl (fun m (item : UInt8 × Nat) =>
        storeByte place m (call.buffer + BitVec.ofNat 64 item.2) item.1.toBitVec) s.mem
    | .oversized _ => s.mem
    | .failed _ bytes => storePartial place s.mem call.buffer bytes
  let sender := storePartial place payload call.sender c.senderBytes
  change Outside place (ReceiveWrites call) s.mem
    (c.senderLength.elim sender fun n => storeWord place sender call.lengthWord 4 n)
  have payloadOnly : Outside place (ReceiveWrites call) s.mem payload := by
    unfold payload
    cases c.reply with
    | oversized _ => exact Outside.refl _ _ _
    | failed _ bytes =>
      apply Outside.storePartial (a := call.buffer) (m := s.mem) (words := bytes)
      intro i hi
      exact Or.inl ⟨i, hi, rfl⟩
    | transferred dg =>
      apply Outside.fold
      intro item member
      have whereAt : item.2 < (dg.bytes.take packetCapacity).length := by
        obtain ⟨byte, index⟩ := item
        rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at member
        exact member.1
      have fits : item.2 < packetCapacity := by simp only [List.length_take] at whereAt; omega
      exact Or.inl ⟨item.2, fits, rfl⟩
  have senderOnly : Outside place (ReceiveWrites call) payload sender :=
    Outside.storePartial (a := call.sender) (fun i hi => Or.inr (Or.inl ⟨i, hi, rfl⟩)) _ c.senderBytes
  have done := payloadOnly.trans senderOnly
  cases c.senderLength with
  | none => exact done
  | some n =>
    exact done.trans (Outside.storeWord (a := call.lengthWord) (n := 4)
      (fun i hi => Or.inr (Or.inr ⟨i, hi, rfl⟩)) sender n)

theorem PollWrites.allowed {place : Placement} {initial : Machine} {call : PollCall}
    (loan : pollLoan place initial call) {a : Address} (permitted : PollWrites call a) :
    inRegions (writableRegions initial) a := by
  rcases permitted with ⟨i, hi, rfl⟩ | ⟨timer, i, hi, rfl⟩
  · exact (loan.2.1 i hi).1
  · exact ((loan.2.2 timer).2 i hi).1

theorem ReceiveWrites.allowed {place : Placement} {initial : Machine} {call : ReceiveCall}
    (loan : receiveLoan place initial call) {a : Address} (permitted : ReceiveWrites call a) :
    inRegions (writableRegions initial) a := by
  rcases permitted with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact (loan.1 i hi).1
  · exact (loan.2.1 i hi).1
  · exact (loan.2.2.2.1 i hi).1

theorem trapPrepare {s : Machine} (user : s.regs.get? .cur_privilege = some .User)
    {before : Address} (atPC : s.regs.get? .PC = some before) :
    (prepare 4 (.ECALL ())).run s = .ok (userEnvCall (pc s)) (put s .nextPC (pc s + 4)) := by
  have shown : pc s = before := by simp [pc, atPC]
  let ready := put s .nextPC (before + 4#64)
  have atReady : ready.regs.get? .PC = some before :=
    (read_put_other s .nextPC .PC _ (by decide)).trans atPC
  have stillUser : ready.regs.get? .cur_privilege = some .User :=
    (read_put_other s .nextPC .cur_privilege _ (by decide)).trans user
  have execute : (executeDecoded (.ECALL ())).run ready = .ok (userEnvCall before) ready :=
    user_trap ready before stillUser atReady
  rw [shown]
  simp only [prepare, run_bind, run_read s .PC before atPC, get_arch_pc, run_next_pc]
  exact execute

theorem completeRegisters {s : Machine} {rf : Registers} (known : agrees s rf)
    (resume ret : Address) (mem : RAM) :
    agrees (complete (put s .nextPC resume) resume ret mem) (update rf .a0 ret) := by
  have still : agrees {s with mem := mem} rf := by
    intro g
    have live := known g
    cases g <;> exact live
  exact agreesPC (agreesNext (agreesWrite (agreesNext still resume) .a0 ret) resume) resume

theorem completeKept {place : Placement} {initial s : Machine} {mem : RAM} {allowed : Address → Prop}
    (preserved : Outside place allowed s.mem mem)
    (writable : ∀ a, allowed a → inRegions (writableRegions initial) a) (resume ret : Address) :
    Kept place initial s (complete (put s .nextPC resume) resume ret mem) := by
  have raw : Kept place initial s {s with mem := mem} := by
    refine ⟨fun _ _ => rfl, ?_, rfl, rfl, rfl, rfl⟩
    intro physical outside
    exact preserved _ (fun addr permit same => outside ⟨addr, writable addr permit, same⟩)
  exact (((raw.put .nextPC resume rfl).put .x10 ret rfl).put .nextPC resume rfl).put .PC resume rfl

end Discv5.ShellReceive.RISCV64.Linux
