import ImportedProofs.Secp256k1Sign.RecordWindowARM64

namespace Discv5.RecordBuild.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.IDVerify.ARM64 (address_effect run_cons)
open Discv5.Baseline (Address)

set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

def atLoop (base : Address) (n : Nat) : Address := base + (if n = 0 then 0x60 else 0x3c)

def forward (s : State) := runDecoded (advance ++ [.bCond .NE (-32)]) s

def beginLoop (s : State) := runDecoded (table ++ [.cbz .W64 false .x21 40]) s

structure LoopHead (base state work : Address) (x : Input) (sk : Vector UInt8 32)
    (i : Nat) (buf : Bytes) (t : State) : Prop where
  pc : t.pc = atLoop base (x.entries.length - i)
  live : t.status = .Running
  stack : t.sp = work
  input : StateInput t.mem state x sk
  cursor : t.readReg64 .x0 = work + BitVec.ofNat 64 buf.length
  stateReg : t.readReg64 .x19 = state
  remaining : t.readReg64 .x21 = BitVec.ofNat 64 (x.entries.length - i)
  slot : t.readReg64 .x22 = location state i
  prior : Buffer t.mem work buf

variable {base state work : Address} {x : Input} {sk : Vector UInt8 32} {s : State}

theorem counter_zero (n : Nat) (small : n ≤ 16) :
    (BitVec.ofNat 64 n == 0#64) = decide (n = 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2^64)]
  rfl

theorem forward_effect (n : Nat) (small : n ≤ 16) (pc : s.pc = base + 0x54)
    (remaining : s.readReg64 .x21 = BitVec.ofNat 64 (n+1)) :
    let t := forward s
    t.pc = atLoop base n ∧ t.status = s.status ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x19 = s.readReg64 .x19 ∧
      t.readReg64 .x21 = BitVec.ofNat 64 n ∧ t.readReg64 .x22 = s.readReg64 .x22 + 96 := by
  let v := s.readReg64 .x21
  let flags := (AddWithCarry64 v (~~~1#64) true).2
  let a := (s.writeReg64 .x22 (s.readReg64 .x22 + 96)).advancePC
  let b := ((a.writeReg64 .x21 (v - 1)).setPState flags).advancePC
  have dec : v - 1#64 = BitVec.ofNat 64 n := by
    rw [show v = _ from remaining,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have cond : ConditionHolds .NE flags = !decide (n = 0) := by
    change (!((AddWithCarry64 v (~~~1#64) true).1 == 0#64)) = _
    rw [addWithCarry64_sub,dec,counter_zero n small]
  have sub : execInstWithSvc noSyscalls (.addSubImm .W64 .SUBS .x21 .x21 1 false) a = b := by
    have reg : a.readReg64 .x21 = v := rfl
    simp [b,flags,execInstWithSvc,execAddSubImm,evalAddSub,State.writeReg,State.readReg,reg,
      show (AddWithCarry64 v 0xfffffffffffffffe#64 true).1 = v - 1#64 from addWithCarry64_sub v 1]
  have run : forward s = if ConditionHolds .NE flags then b.setPC (b.pc + (-32)) else b.advancePC := by
    unfold forward advance
    rw [List.cons_append,List.cons_append,List.nil_append,run_cons,address_effect]
    change runDecoded [_ , _] a = _
    simp only [runDecoded, sub]
    rfl
  have next : b.pc = base + 0x5c := by
    change s.pc + 4 + 4 = _
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  rw [run,cond]
  by_cases h : n = 0
  · simp only [h,decide_true,Bool.not_true, Bool.false_eq_true,if_false]
    refine ⟨?_,rfl,rfl,rfl,rfl,rfl,by exact h ▸ dec,rfl⟩
    change b.pc + 4 = _
    rw [next,BitVec.add_assoc]
    rfl
  · simp only [decide_eq_false h,Bool.not_false,if_true]
    refine ⟨?_,rfl,rfl,rfl,rfl,rfl,dec,rfl⟩
    change b.pc + (-32) = _
    rw [next,BitVec.add_assoc,atLoop,if_neg h]
    rfl

theorem begin_head (pc : s.pc = base + 0x30) (live : s.status = .Running)
    (stack : s.sp = work) (input : StateInput s.mem state x sk)
    (cursor : s.readReg64 .x0 = work + BitVec.ofNat 64 (prefixBytes x 0).length)
    (reg : s.readReg64 .x19 = state) (prior : Buffer s.mem work (prefixBytes x 0))
    (read : s.mem.canRead (state + 496) 8 = true) :
    LoopHead base state work x sk 0 (prefixBytes x 0) (beginLoop s) := by
  let t := runDecoded table s
  obtain ⟨next,sp,running,ram,dst,ptr,len,slot⟩ := table_effect s (reg.symm ▸ read)
  have count : t.readReg64 .x21 = BitVec.ofNat 64 x.entries.length := by
    rw [show t = _ from rfl,len,reg,← input.count,BitVec.ofNat_toNat]
    simp
  have zero : t.readReg64 .x21 = 0 ↔ x.entries.length = 0 := by
    rw [count,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (by have bound : x.entries.length ≤ 16 := input.valid.1; omega)]
    rfl
  have effect : beginLoop s = if x.entries.length = 0 then t.setPC (t.pc + 40) else t.advancePC := by
    change runDecoded [.cbz .W64 false .x21 40] t = _
    simp only [← zero]
    simp [runDecoded,execInstWithSvc,State.readReg64,State.readReg]
  have dest : t.pc = base + 0x38 := by rw [next,pc,BitVec.add_assoc];rfl
  have cells : t.mem = s.mem := ram
  have addr : t.readReg64 .x22 = location state 0 := slot.trans (by rw [reg];rfl)
  have path : (beginLoop s).pc = atLoop base (x.entries.length - 0) := by
    rw [effect,atLoop,Nat.sub_zero]
    split <;> simp [State.setPC,State.advancePC,dest,BitVec.add_assoc]
  rw [effect] at path ⊢
  by_cases empty : x.entries.length = 0 <;>
    first | rw [if_pos empty] at path ⊢ | rw [if_neg empty] at path ⊢
  all_goals
    exact ⟨path,running.trans live,sp.trans stack,show StateInput t.mem state x sk from cells.symm ▸ input,
      dst.trans cursor,ptr.trans reg,count,addr,show Buffer t.mem work _ from cells.symm ▸ prior⟩

theorem next_head {i : Nat} {e : EntrySet.Entry} (it : Iteration x i e)
    (pc : s.pc = base + 0x54) (live : s.status = .Running) (stack : s.sp = work)
    (input : StateInput s.mem state x sk)
    (cursor : s.readReg64 .x0 = work + BitVec.ofNat 64 (prefixBytes x (i+1)).length)
    (reg : s.readReg64 .x19 = state)
    (left : s.readReg64 .x21 = BitVec.ofNat 64 (x.entries.length - i))
    (addr : s.readReg64 .x22 = location state i) (prior : Buffer s.mem work (prefixBytes x (i+1))) :
    LoopHead base state work x sk (i+1) (prefixBytes x (i+1)) (forward s) := by
  have bound : x.entries.length ≤ 16 := input.valid.1
  rw [it.remaining] at left
  obtain ⟨step,running,sp,ram,dst,ptr,count,next⟩ := forward_effect _ (by omega) pc left
  refine ⟨step,running.trans live,sp.trans stack,ram.symm ▸ input,dst.trans cursor,
    ptr.trans reg,count,?_,ram.symm ▸ prior⟩
  rw [next,addr,location,location,it.next.1,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

end Discv5.RecordBuild.ARM64
