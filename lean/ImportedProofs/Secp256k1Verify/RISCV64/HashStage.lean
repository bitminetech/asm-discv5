import ImportedProofs.Secp256k1Verify.RISCV64.RejectS
import ImportedProofs.Secp256k1Verify.RISCV64.LoadHash
import ImportedProofs.Secp256k1Verify.RISCV64.ReducePath
import ImportedProofs.Secp256k1Verify.RISCV64.ScalarLocal

namespace Discv5.Imported.Secp256k1Verify.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay checkFragment)
open Crypto.P256.ModPow.RISCV64 (run Writable read_limbs_of_agreement)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.X25519.Invert.RISCV64 (observations)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Writable.replay)


set_option maxRecDepth 65000
set_option maxHeartbeats 7000000

def hashValue (s : CPU) := (digestWords s.mem (s.reg 11)).value

structure HashPrepared (s t u : CPU) : Prop where
  pc : u.pc = s.pc + 0x53c#64
  state : ScalarState s u
  first : localWord s u 544 = rValue s
  second : localWord s u 576 = sValue s
  hash : localWord s u 608 = hashValue s % order
  frame : ∀ p, ¬ (pointSlot s 544 96).Contains p → u.mem.cells p = t.mem.cells p

theorem Entry.save_scalar {s u : CPU} {pre : List (List Access)} (h : Entry s)
    (past : Replay (images s.pc) s pre u) (off : Nat) (fits : off + 32 ≤ 944)
    (atOff : Nat) (pc : u.pc = s.pc + BitVec.ofNat 64 atOff)
    (sp : u.reg 2 = s.reg 2 - 944#64) (align : (992 + off) % 8 = 0)
    (checked : checkFragment (images s.pc) .verify atOff (storeScalar (BitVec.ofNat 64 off)) = true) :
    Replay (images s.pc) u (observations (storeScalar (BitVec.ofNat 64 off)) u)
      (run (storeScalar (BitVec.ofNat 64 off)) u) := by
  have access := data_grants (ops := storeScalar (BitVec.ofNat 64 off)) (s := u) (by
    rw [save_writes]
    intro event member
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨delta, atDelta, rfl⟩ := member
    have base (k : Nat) : u.reg 2 + (BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
        (stack s).base + BitVec.ofNat 64 (992 + off + k) := by
      rw [sp]
      change s.reg 2 - 944#64 + _ = (s.reg 2 - 1936#64) + _
      simp only [BitVec.ofNat_add]
      bv_omega
    let data := Writable.replay h.stackWrite past
    rcases atDelta with eq | eq | eq | eq <;> subst delta
    · change Access.permitted u.mem (.write (u.reg 2 + (BitVec.ofNat 64 off + BitVec.ofNat 64 0)) .double) = true
      rw [base 0]
      exact data.window (992+off+0) (by omega) (by change _ ≤ 1936; omega)
    · change Access.permitted u.mem (.write (u.reg 2 + (BitVec.ofNat 64 off + BitVec.ofNat 64 8)) .double) = true
      rw [base 8]
      exact data.window (992+off+8) (by omega) (by change _ ≤ 1936; omega)
    · change Access.permitted u.mem (.write (u.reg 2 + (BitVec.ofNat 64 off + BitVec.ofNat 64 16)) .double) = true
      rw [base 16]
      exact data.window (992+off+16) (by omega) (by change _ ≤ 1936; omega)
    · change Access.permitted u.mem (.write (u.reg 2 + (BitVec.ofNat 64 off + BitVec.ofNat 64 24)) .double) = true
      rw [base 24]
      exact data.window (992+off+24) (by omega) (by change _ ≤ 1936; omega))
  exact wrapper_replay checked pc (past.keeps_code h.loaded) (past.keeps_exec (h.executable .verify)) access

private theorem reduction_check (base : Addr) : checkFragment (images base) .verify 0x4a6 reduceOrder = true :=
  reduction_sites.1

private theorem store_check (base : Addr) : checkFragment (images base) .verify 0x52c (storeScalar 0x260) = true :=
  publish_sites.2.2.2.2

private theorem hash_step_bound : (storeScalar 576#64).length + (loadWords 18 0).length +
    reduceOrder.length + (storeScalar 608#64).length ≤ 250 := by decide +kernel

attribute [local irreducible] loadedHash reduceOrder

private def loadHashCost := (storeScalar 576#64).length + (loadWords 18 0).length
private def saveHashCost := reduceOrder.length + (storeScalar 608#64).length

def reducedHash (w : CPU) := run reduceOrder w

def hashSuffixTrace (w : CPU) :=
  observations reduceOrder w ++ observations (storeScalar 608#64) (reducedHash w)

def hashTrace (u : CPU) := hashPrefixTrace u ++ hashSuffixTrace (loadedHash u)

private structure HashLoaded (s t u w : CPU) : Prop where
  pc : w.pc = s.pc + 0x4a6#64
  sp : w.reg 2 = s.reg 2 - 944#64
  output : w.reg 20 = s.reg 13
  ptr : w.reg 25 = s.pc + 0x1820#64
  decodedHash : (comparisonWords w).value = hashValue s
  modulus : (modulusWordsAt w).value = order
  memory : w.mem = writeLimbs u.mem (pointSlot s 576 32).base (comparisonWords u)
  outside : ∀ p, ¬ (stack s).Contains p → w.mem.cells p = s.mem.cells p

private theorem Entry.load_verified_hash {s t u : CPU} {pre : List (List Access)} (h : Entry s)
    (curve : CurveConstants s) (past : Replay (images s.pc) s pre u)
    (lifted : LiftReturned s t) (test : STest s t u)
    (good : ¬ (sValue s = 0 ∨ halfOrder < sValue s)) :
    ∃ w events, Replay (images s.pc) u events w ∧ HashLoaded s t u w ∧ events.length ≤ loadHashCost ∧
      w = loadedHash u ∧ events = hashPrefixTrace u := by
  have start : u.pc = s.pc + 0x36e#64 := by rw [test.pc, if_neg good]
  obtain ⟨load, decoded⟩ := h.read_hash_stage past start test.stack test.hash
  let w := loadedHash u
  have wSp := (decoded.preserved 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans test.stack
  have wOut := (decoded.preserved 20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans test.output
  have ptr := (decoded.preserved 25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans test.modulus
  have sMem : w.mem = writeLimbs u.mem (pointSlot s 576 32).base (comparisonWords u) := by
    rw [decoded.memory, point_slot_base, test.stack]
  have fits (off : Nat) (inSlots : 544 ≤ off ∧ off + 32 ≤ 640) :
      992 + off + 32 ≤ (stack s).bytes := by change _ ≤ 1936; omega
  have rInside := regionSlice_inside (stack s) 1536 32 h.stackRead.extent (fits 544 (by decide))
  have sInside := regionSlice_inside (stack s) 1568 32 h.stackRead.extent (fits 576 (by decide))
  have wFrame (p : Addr) (away : ¬ (stack s).Contains p) : w.mem.cells p = s.mem.cells p := by
    rw [sMem, h.scalar_store_frame u.mem 576 _ p (by decide) (fun hit => away (sInside p hit)),
      test.changes p (fun hit => away (rInside p hit))]
    exact h.lift_return_outside lifted p away
  have equalHash : (comparisonWords w).value = hashValue s := by
    have same := digest_preserved s.mem w.mem (hash s) h.hashValid 0 (by change _ ≤ 32; decide)
      (fun p hit => wFrame p (fun stk => h.stackHash p ⟨stk,hit⟩))
    rw [decoded.scalar]
    simpa only [hash, BitVec.add_zero, hashValue] using congrArg Crypto.P256.ModAdd.Words.value same
  have modulus : (modulusWordsAt w).value = order := by
    let slot := regionSlice (linked s) 0x1820 32
    have room : 0x1820 + 32 ≤ (linked s).bytes := by change _ ≤ 0x1988; decide
    have equal := read_limbs_of_agreement s.mem w.mem slot (regionSlice_valid _ _ _ h.imageRead.extent room)
      (by change 32 ≤ 32; decide) (fun p hit => wFrame p (fun stk => h.stackImage p
        ⟨stk,regionSlice_inside _ _ _ h.imageRead.extent room p hit⟩))
    have form : modulusWordsAt w = readLimbs w.mem slot.base := by
      unfold modulusWordsAt readLimbs
      rw [ptr]
      rfl
    rw [form, equal]
    exact curve.orderValue
  refine ⟨w,_,load,⟨decoded.pc,wSp,wOut,ptr,equalHash,modulus,sMem,wFrame⟩,?_,rfl,rfl⟩
  simp only [hashPrefixTrace, List.length_append, observations_length, loadHashCost]
  rfl

private theorem Entry.hash_reduce_replay {s t u w : CPU} {pre : List (List Access)} (h : Entry s)
    (past : Replay (images s.pc) s pre w) (loaded : HashLoaded s t u w) :
    ∃ z events, Replay (images s.pc) w events z ∧ Reduced w z ∧
      z.pc = s.pc + 0x52c#64 ∧ events.length = reduceOrder.length ∧
      z = reducedHash w ∧ events = observations reduceOrder w := by
  have effect := reduce_order_effect w loaded.modulus
  refine ⟨_,_,h.reduce_stage past 0x4a6 loaded.pc loaded.ptr (reduction_check s.pc),effect,?_,?_,rfl,rfl⟩
  · rw [effect.pc, loaded.pc, BitVec.add_assoc]; rfl
  · exact observations_length _ _

private theorem Entry.save_verified_hash {s t u w : CPU} {pre : List (List Access)} (h : Entry s)
    (past : Replay (images s.pc) s pre w) (test : STest s t u) (loaded : HashLoaded s t u w) :
    ∃ v events, Replay (images s.pc) w events v ∧ HashPrepared s t v ∧ events.length ≤ saveHashCost ∧ events = hashSuffixTrace w := by
  obtain ⟨z, events, reduce, reduced, atStore, count, zExact, eExact⟩ := h.hash_reduce_replay past loaded
  let v := run (storeScalar (BitVec.ofNat 64 608)) z
  have fits (off : Nat) (inSlots : 544 ≤ off ∧ off + 32 ≤ 640) :
      992 + off + 32 ≤ (stack s).bytes := by change _ ≤ 1936; omega
  have sMem := loaded.memory
  have sp := reduced.stack.trans loaded.sp
  have write := h.save_scalar (past.append reduce) 608 (by decide) 0x52c
    atStore sp (by decide) (store_check s.pc)
  have effect := store_scalar_effect z (BitVec.ofNat 64 608)
  have last : v.mem = writeLimbs w.mem (pointSlot s 608 32).base (comparisonWords z) := by
    rw [effect.memory, reduced.mem, point_slot_base, sp]
  have hInside := regionSlice_inside (stack s) 1600 32 h.stackRead.extent (fits 608 (by decide))
  have eqOutside (p : Addr) (away : ¬ (stack s).Contains p) : v.mem.cells p = s.mem.cells p := by
    rw [last, h.scalar_store_frame w.mem 608 _ p (by decide) (fun hit => away (hInside p hit))]
    exact loaded.outside p away
  have reg (i : Crypto.RISCV64.Reg) : v.reg i = z.reg i :=
    congrArg (fun regs => (CPU.mk 0 regs z.mem).reg i) effect.registers
  have slotAgreement (before after : Crypto.RISCV64.Memory) (off : Nat)
      (fit : 992 + off + 32 ≤ (stack s).bytes)
      (same : ∀ p, (pointSlot s off 32).Contains p → after.cells p = before.cells p) :
      (readLimbs after (pointSlot s off 32).base).value =
        (readLimbs before (pointSlot s off 32).base).value :=
    congrArg Crypto.P256.ModAdd.Words.value
      (read_limbs_of_agreement before after _ (regionSlice_valid _ _ _ h.stackRead.extent fit) (by change 32 ≤ 32; decide) same)
  have afterR : localWord s v 544 = rValue s := by
    unfold localWord
    rw [slotAgreement w.mem v.mem 544 (fits 544 (by decide)) (by
      intro p hit
      rw [last]
      exact h.scalar_store_frame w.mem 608 _ p (by decide)
        (fun wrote => regionSlices_disjoint _ 1536 32 1600 32 h.stackRead.extent (by decide) (fits 608 (by decide)) p ⟨hit,wrote⟩))]
    rw [slotAgreement u.mem w.mem 544 (fits 544 (by decide)) (by
      intro p hit
      rw [sMem]
      exact h.scalar_store_frame u.mem 576 _ p (by decide)
        (fun wrote => regionSlices_disjoint _ 1536 32 1568 32 h.stackRead.extent (by decide) (fits 576 (by decide)) p ⟨hit,wrote⟩))]
    exact test.firstScalar
  have afterS : localWord s v 576 = sValue s := by
    unfold localWord
    rw [slotAgreement w.mem v.mem 576 (fits 576 (by decide)) (by
      intro p hit
      rw [last]
      exact h.scalar_store_frame w.mem 608 _ p (by decide)
        (fun wrote => regionSlices_disjoint _ 1568 32 1600 32 h.stackRead.extent (by decide) (fits 608 (by decide)) p ⟨hit,wrote⟩))]
    rw [sMem, read_written_scalar]
    exact test.secondScalar
  refine ⟨v, _, reduce.append write, ⟨?_, ⟨(reg 2).trans sp,
    (reg 20).trans (reduced.output.trans loaded.output), (reg 25).trans (reduced.orderPtr.trans loaded.ptr),
    fun p hit => eqOutside p (fun stk => h.stackImage p ⟨stk,hit⟩)⟩, afterR, afterS, ?_, ?_⟩, ?_, ?_⟩
  · rw [effect.pc, atStore, BitVec.add_assoc]
    rfl
  · unfold localWord
    rw [last, read_written_scalar, reduced.value, loaded.decodedHash]
  · intro p away
    have frame (off : Nat) (lo : 544 ≤ off) (hi : off + 32 ≤ 640) : ¬ (pointSlot s off 32).Contains p :=
      fun hit => away (Crypto.HMACSHA256.regionSlice_subset (stack s) (992+off) 32 1536 96
        h.stackRead.extent (by omega) (by omega) (by change _ ≤ 1936; decide) p hit)
    rw [last, h.scalar_store_frame w.mem 608 _ p (by decide) (frame 608 (by decide) (by decide)),
      sMem, h.scalar_store_frame u.mem 576 _ p (by decide) (frame 576 (by decide) (by decide))]
    exact test.changes p (frame 544 (by decide) (by decide))
  · simp only [List.length_append, count, observations_length, saveHashCost]
    rfl
  · unfold hashSuffixTrace
    rw [← zExact, ← eExact]

theorem Entry.hash_stage_observed {s t u : CPU} {pre : List (List Access)} (h : Entry s)
    (curve : CurveConstants s) (past : Replay (images s.pc) s pre u)
    (lifted : LiftReturned s t) (test : STest s t u)
    (good : ¬ (sValue s = 0 ∨ halfOrder < sValue s)) :
    ∃ v, Replay (images s.pc) u (hashTrace u) v ∧ HashPrepared s t v ∧ (hashTrace u).length ≤ 250 := by
  obtain ⟨w,e₁,read,loaded,n₁,wExact,eExact⟩ := h.load_verified_hash curve past lifted test good
  obtain ⟨v,e₂,save,result,n₂,saveExact⟩ := h.save_verified_hash (past.append read) test loaded
  have trace : e₁ ++ e₂ = hashTrace u := by rw [hashTrace, eExact, saveExact, wExact]
  rw [← trace]
  refine ⟨v,read.append save,result,?_⟩
  rw [List.length_append]
  exact (Nat.add_le_add n₁ n₂).trans (by
    unfold loadHashCost saveHashCost
    rw [← Nat.add_assoc]
    exact hash_step_bound)

theorem Entry.hash_stage {s t u : CPU} {pre : List (List Access)} (h : Entry s)
    (curve : CurveConstants s) (past : Replay (images s.pc) s pre u)
    (lifted : LiftReturned s t) (test : STest s t u)
    (good : ¬ (sValue s = 0 ∨ halfOrder < sValue s)) :
    ∃ v events, Replay (images s.pc) u events v ∧ HashPrepared s t v ∧ events.length ≤ 250 := by
  obtain ⟨v, replay, prepared, bound⟩ := h.hash_stage_observed curve past lifted test good
  exact ⟨v, hashTrace u, replay, prepared, bound⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
