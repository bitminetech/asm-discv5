import ImportedProofs.Secp256k1PublicKey.RISCV64.Certification
import ImportedProofs.Secp256k1PublicKey.RISCV64.UserRejection

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open AES128GHASH.RV64 (loadStart loadSuffix loadBE appendByteCode)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Secp256k1PointDouble.RISCV64 (spill reserve reserve_stack save)

private def liftByte (op : Crypto.AES128CTR.RISCV64.Op) : Op := .core (.core op)
private def liftCompare (op : BaseOp) : Op := .core (.core (.core op))

private theorem byte_after (code : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    executeWrapper (code.map liftByte) s = runDecoded code s := byte_execution _ _

private theorem fixed_base (s : CPU) (dst : Reg) (w : Addr) (different : dst ≠ 9#5) :
    (s.put dst w).reg 9 = s.reg 9 := by
  rw [Crypto.RISCV64.reg_put]
  split
  · contradiction
  · split
    · rename_i same
      exact False.elim (different same.symm)
    · rfl

private theorem byte_start (dst : Reg) (off : Addr) (s : CPU) (different : dst ≠ 9#5) :
    dataTrace ((loadStart dst 9 off).map liftByte) s = [[Access.read (s.reg 9 + off) .byte]] ∧
    (runDecoded (loadStart dst 9 off) s).reg 9 = s.reg 9 := by
  refine ⟨rfl, ?_⟩
  change ((s.advance 4).put dst ((s.mem.read8 (s.reg 9 + off)).zeroExtend 64)).reg 9 = _
  exact fixed_base _ _ _ different

private theorem byte_next (dst : Reg) (off : Addr) (s : CPU) (different : dst ≠ 9#5) :
    dataTrace ((appendByteCode dst 9 31 off).map liftByte) s = [[], [Access.read (s.reg 9 + off) .byte], []] ∧
    (runDecoded (appendByteCode dst 9 31 off) s).reg 9 = s.reg 9 := by
  let shifted := (s.advance 2).put dst (s.reg dst <<< 8)
  have kept : shifted.reg 9 = s.reg 9 := by
    exact fixed_base _ _ _ different
  let read := (shifted.advance 4).put 31 ((shifted.mem.read8 (shifted.reg 9 + off)).zeroExtend 64)
  have afterRead : read.reg 9 = s.reg 9 := by
    exact (fixed_base _ _ _ (by decide : 31#5 ≠ 9#5)).trans kept
  constructor
  · change [[], [Access.read (shifted.reg 9 + off) .byte], []] = _
    rw [kept]
  · change ((read.advance 4).put dst (read.reg dst ||| read.reg 31)).reg 9 = _
    exact (fixed_base _ _ _ different).trans afterRead

private def byteGroups (p off : Addr) (n : Nat) : List (List Access) :=
  (List.range n).flatMap fun i => [[], [Access.read (p + (off + BitVec.ofNat 64 (i+1))) .byte], []]

private theorem byte_tail (dst : Reg) (off : Addr) (n : Nat) (s : CPU) (different : dst ≠ 9#5) :
    dataTrace ((loadSuffix dst 9 31 off n).map liftByte) s = byteGroups (s.reg 9) off n ∧
    (runDecoded (loadSuffix dst 9 31 off n) s).reg 9 = s.reg 9 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨trace, r⟩ := ih
    have next := byte_next dst (off + BitVec.ofNat 64 (n+1)) (runDecoded (loadSuffix dst 9 31 off n) s) different
    rw [loadSuffix, List.map_append, dataTrace_append, byte_after, Crypto.AES128CTR.RISCV64.run_append, trace, next.1, r]
    exact ⟨by simp [byteGroups, List.range_succ], next.2.trans r⟩

private def wordGroups (p off : Addr) : List (List Access) :=
  [Access.read (p + off) .byte] :: byteGroups p off 7

private theorem byte_word (dst : Reg) (off : Addr) (s : CPU) (different : dst ≠ 9#5) :
    dataTrace ((loadBE dst 9 31 off).map liftByte) s = wordGroups (s.reg 9) off ∧
    (runDecoded (loadBE dst 9 31 off) s).reg 9 = s.reg 9 := by
  have initial := byte_start dst off s different
  have tail := byte_tail dst off 7 (runDecoded (loadStart dst 9 off) s) different
  rw [loadBE, List.map_append, dataTrace_append, byte_after, Crypto.AES128CTR.RISCV64.run_append, initial.1,
    tail.1, initial.2]
  exact ⟨rfl, tail.2.trans initial.2⟩

def scalarGroups (p : Addr) : List (List Access) :=
  wordGroups p 0 ++ wordGroups p 8 ++ wordGroups p 16 ++ wordGroups p 24

private theorem execute_append (a b : List Op) (s : CPU) :
    executeWrapper (a ++ b) s = executeWrapper b (executeWrapper a s) := List.foldl_append

attribute [local irreducible] loadBE

set_option maxRecDepth 14000 in
theorem scalar_trace (s : CPU) : dataTrace ((readScalar 0).map liftByte) s = scalarGroups (s.reg 9) := by
  let a := runDecoded (loadBE 17 9 31 0) s
  let b := runDecoded (loadBE 16 9 31 8) a
  let c := runDecoded (loadBE 15 9 31 16) b
  have ra := byte_word 17 0 s (by decide)
  have rb := byte_word 16 8 a (by decide)
  have rc := byte_word 15 16 b (by decide)
  have rd := byte_word 14 24 c (by decide)
  simp only [readScalar, List.map_append, dataTrace_append, execute_append, byte_after]
  change dataTrace ((loadBE 17 9 31 0).map liftByte) s ++ dataTrace ((loadBE 16 9 31 8).map liftByte) a ++
    dataTrace ((loadBE 15 9 31 16).map liftByte) b ++ dataTrace ((loadBE 14 9 31 24).map liftByte) c = _
  rw [ra.1, rb.1, rc.1, rd.1, rc.2, rb.2, ra.2]
  rfl

private def saveGroups (p : Addr) (slots : List FrameSlot) : List (List Access) :=
  slots.map fun slot => [Access.write (p + BitVec.ofNat 64 (288 + 8 * slot.index)) .double]

private theorem save_groups (slots : List FrameSlot) (s : CPU) :
    dataTrace ((slots.map save).map Op.core) s = saveGroups (s.reg 2) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    change [Access.write (s.reg 2 + BitVec.ofNat 64 (288 + 8 * slot.index)) .double] ::
      dataTrace ((tail.map save).map Op.core) ((save slot).step s) = _
    rw [ih]
    rfl

def frameGroups (sp : Addr) : List (List Access) :=
  [] :: (saveGroups (sp - 400#64) frameSlots ++ [[], []])

theorem frame_trace (s : CPU) : dataTrace (openFrame.map Op.core) s = frameGroups (s.reg 2) := by
  rw [openFrame, List.map_append, dataTrace_append, core_execution, spill]
  change [] :: dataTrace ((frameSlots.map save).map Op.core) (reserve.step s) ++ [[], []] = _
  rw [save_groups, reserve_stack]
  rfl

private def comparisonBase (comparisonReg : Reg) (off : Addr) : List BaseOp :=
  [Crypto.X25519.Add.RISCV64.scalar (.load .double 6 30 off) 4, .sltu 7 comparisonReg 6,
   .core (.core (.sub 28 comparisonReg 6)), .sltu 28 28 5,
   Crypto.X25519.Add.RISCV64.scalar (.or 5 7 28) 4]

private def comparisonHead : List BaseOp :=
  [Crypto.X25519.Add.RISCV64.scalar (.load .double 6 30 0) 4, .sltu 5 14 6]

private def compareGroups (p : Addr) : List (List Access) :=
  [[.read p .double], []] ++
    [[.read (p + 8#64) .double], [], [], [], []] ++
    [[.read (p + 16#64) .double], [], [], [], []] ++
    [[.read (p + 24#64) .double], [], [], [], []] ++ [[], [], [], [], [], [], []]

private theorem compare_lowered (code : List BaseOp) (s : CPU) :
    executeWrapper (code.map liftCompare) s = Crypto.Poly1305.RISCV64.execute code s :=
  comparison_execution code s

set_option linter.unusedSimpArgs false in
private theorem compare_head_trace (s : CPU) :
    dataTrace (comparisonHead.map liftCompare) s = [[.read (s.reg 30) .double], []] ∧
      (Crypto.Poly1305.RISCV64.execute comparisonHead s).reg 30 = s.reg 30 := by
  refine ⟨by change [[Access.read (s.reg 30 + 0#64) .double], []] = _; rw [BitVec.add_zero], ?_⟩
  simp (config := {decide := true}) [comparisonHead, Crypto.Poly1305.RISCV64.execute,
    Crypto.X25519.Add.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step]

set_option linter.unusedSimpArgs false in
private theorem comparison_trace (s : CPU) (r : Reg) (off : Addr) :
    dataTrace ((comparisonBase r off).map liftCompare) s = [[.read (s.reg 30 + off) .double], [], [], [], []] ∧
      (Crypto.Poly1305.RISCV64.execute (comparisonBase r off) s).reg 30 = s.reg 30 := by
  refine ⟨rfl, ?_⟩
  simp (config := {decide := true}) [comparisonBase, Crypto.Poly1305.RISCV64.execute,
    Crypto.X25519.Add.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step]

private theorem gate_trace (s : CPU) : dataTrace (gateCode.map liftCompare) s = [[], [], [], [], [], [], []] := rfl

set_option maxRecDepth 14000 in
theorem compare_trace (s : CPU) :
    dataTrace ((compareCode ++ gateCode).map liftCompare) s = compareGroups (s.reg 30) := by
  have code : compareCode = comparisonHead ++ comparisonBase 15 8 ++ comparisonBase 16 16 ++ comparisonBase 17 24 := rfl
  let a := Crypto.Poly1305.RISCV64.execute comparisonHead s
  let b := Crypto.Poly1305.RISCV64.execute (comparisonBase 15 8) a
  let c := Crypto.Poly1305.RISCV64.execute (comparisonBase 16 16) b
  have ra := compare_head_trace s
  have rb := comparison_trace a 15 8
  have rc := comparison_trace b 16 16
  have rd := comparison_trace c 17 24
  simp only [code, List.map_append, dataTrace_append, execute_append, compare_lowered]
  change dataTrace (comparisonHead.map liftCompare) s ++
    dataTrace ((comparisonBase 15 8).map liftCompare) a ++ dataTrace ((comparisonBase 16 16).map liftCompare) b ++
    dataTrace ((comparisonBase 17 24).map liftCompare) c ++ dataTrace (gateCode.map liftCompare) _ = _
  rw [ra.1, rb.1, rc.1, rd.1, gate_trace, rc.2, rb.2, ra.2]
  rfl

private theorem readAddress_trace (s : CPU) : dataTrace (readOrderAddress.map Op.core) s = [[], []] := rfl

def dispatchGroups (base key sp : Addr) : List (List Access) :=
  ((frameGroups sp ++ scalarGroups key) ++ [[], []]) ++ compareGroups (base + 0x2d90#64)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
theorem dispatch_trace {base : Addr} {s : CPU} (entry : s.pc = base) :
    dataTrace dispatchOps s = dispatchGroups base (s.reg 10) (s.reg 2) := by
  let opened := Crypto.X25519.Invert.RISCV64.execute openFrame s
  let read := runDecoded (readScalar 0) opened
  have frame := open_effect s
  have scalarRead := read_scalar 0 opened
  have table := order_address read
  have tableAddr : (atCompare s).reg 30 = base + 0x2d90#64 := by
    rw [show (atCompare s).reg 30 = _ from table.2.1, show read.pc = _ from scalarRead.pc,
      show opened.pc = _ from frame.pc, entry]
    simp [BitVec.add_assoc]
  simp only [dispatchOps, dataTrace_append, execute_append, core_execution]
  change ((dataTrace (openFrame.map Op.core) s ++ dataTrace ((readScalar 0).map liftByte) opened) ++
    dataTrace (readOrderAddress.map Op.core) (executeWrapper ((readScalar 0).map liftByte) opened)) ++
    dataTrace ((compareCode ++ gateCode).map liftCompare)
      (Crypto.X25519.Invert.RISCV64.execute readOrderAddress (executeWrapper ((readScalar 0).map liftByte) opened)) = _
  rw [byte_after]
  change ((dataTrace (openFrame.map Op.core) s ++ dataTrace ((readScalar 0).map liftByte) opened) ++
    dataTrace (readOrderAddress.map Op.core) read) ++ dataTrace ((compareCode ++ gateCode).map liftCompare) (atCompare s) = _
  rw [frame_trace, scalar_trace, show opened.reg 9 = _ from frame.scalar, readAddress_trace, compare_trace, tableAddr]
  rfl

set_option maxRecDepth 30000 in
theorem dispatch_certified {base : Addr} {s : CPU} (text : TextAdmission base s) (entry : s.pc = base)
    (allowed : ∀ grp ∈ dispatchGroups base (s.reg 10) (s.reg 2), ∀ a ∈ grp, a.permitted s.mem = true) :
    WrapperCertified base s dispatchOps := by
  apply linear_fragment_certified (off := 0) text (by simpa using entry)
  · decide +kernel
  · decide +kernel
  · apply data_admitted_of_trace
    rw [dispatch_trace entry]
    exact allowed

private theorem word_group {p : Addr} {off : Nat} {g : List Access} {a : Access}
    (h : g ∈ wordGroups p (BitVec.ofNat 64 off)) (member : a ∈ g) :
    ∃ i < 8, a = Access.read (p + BitVec.ofNat 64 (off + i)) .byte := by
  rcases List.mem_cons.mp h with rfl | tail
  · refine ⟨0, by decide, ?_⟩
    simpa using member
  · obtain ⟨i, fit, inside⟩ := List.mem_flatMap.mp tail
    have less := List.mem_range.mp fit
    have eq : a = Access.read (p + (BitVec.ofNat 64 off + BitVec.ofNat 64 (i+1))) .byte := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl | rfl
      · cases member
      · exact List.mem_singleton.mp member
      · cases member
    refine ⟨i+1, by omega, ?_⟩
    rw [eq]
    congr 2
    exact (BitVec.ofNat_add _ _).symm

structure DispatchAccess (base : Addr) (s : CPU) : Prop where
  scalar : ∀ i < 32, (Access.read (s.reg 10 + BitVec.ofNat 64 i) .byte).permitted s.mem = true
  spill : ∀ i < 13, (Access.write (s.reg 2 - 400#64 + BitVec.ofNat 64 (288 + 8 * i)) .double).permitted s.mem = true
  orderRead : ∀ i < 4, (Access.read (base + 0x2d90#64 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

theorem DispatchAccess.dispatch {base : Addr} {s : CPU}
    (h : DispatchAccess base s) (text : TextAdmission base s) (entry : s.pc = base) :
    WrapperCertified base s dispatchOps := by
  apply dispatch_certified text entry
  intro g groups a member
  have scalar (i : Nat) (fit : i + 8 ≤ 32) (observed : g ∈ wordGroups (s.reg 10) (BitVec.ofNat 64 i)) :
      a.permitted s.mem = true := by
    obtain ⟨n, bound, rfl⟩ := word_group observed member
    exact h.scalar (i+n) (by omega)
  unfold dispatchGroups at groups
  rcases List.mem_append.mp groups with left | orderGroups
  · rcases List.mem_append.mp left with left | noData
    · rcases List.mem_append.mp left with frame | key
      · rcases List.mem_cons.mp frame with rfl | stack
        · cases member
        rcases List.mem_append.mp stack with saved | noData
        · obtain ⟨slot, hit, rfl⟩ := List.mem_map.mp saved
          rw [List.mem_singleton.mp member]
          have shape : ∀ sl ∈ frameSlots, sl.index < 13 := by decide +kernel
          exact h.spill slot.index (shape slot hit)
        · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at noData
          subst g
          cases member
      · unfold scalarGroups at key
        rcases List.mem_append.mp key with prev | final
        · rcases List.mem_append.mp prev with earlier | third
          · rcases List.mem_append.mp earlier with first | second
            · exact scalar 0 (by decide) first
            · exact scalar 8 (by decide) second
          · exact scalar 16 (by decide) third
        · exact scalar 24 (by decide) final
    · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at noData
      subst g
      cases member
  · have read : ∀ v ∈ compareGroups (base + 0x2d90#64), ∀ a ∈ v,
        a ∈ ([0, 1, 2, 3].map fun i : Nat => Access.read
          (base + 0x2d90#64 + BitVec.ofNat 64 (8 * i)) .double) := by
      intro v occurs event found
      simp [compareGroups] at occurs
      rcases occurs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
    obtain ⟨i, fit, rfl⟩ := List.mem_map.mp (read _ orderGroups _ member)
    exact h.orderRead i (by simp at fit; omega)

end Discv5.Imported.Secp256k1PublicKey.RISCV64
