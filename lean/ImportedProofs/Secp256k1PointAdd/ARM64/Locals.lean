import ImportedProofs.Secp256k1PointAdd.ARM64.Geometry

namespace Discv5.Imported.Secp256k1PointAdd.ARM64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame preservesRegisters)
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_canRead)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.P256.ModPow.ARM64 (cells_preserved limbs_written)

def slotValue (s : Arm64.State) (m : Arm64.Memory) (slot : Slot) : Nat :=
  ValueAt m (slotRegion s slot).base

def SlotMap := Slot → Option FieldElement

def LocalView (entry : Arm64.State) (memory : Arm64.Memory) (map : SlotMap) : Prop :=
  ∀ slot v, map slot = some v →
    slotValue entry memory slot < prime ∧ montgomeryDecode (slotValue entry memory slot) = v

def readMap (map : SlotMap) : Operand → Option FieldElement
  | .localSlot i => map i
  | .b3 => some 21

def applyMap (map : SlotMap) (stage : Stage) : Option SlotMap := do
  let left ← readMap map stage.left
  let right ← readMap map stage.right
  pure fun i => if i = stage.result then some (stage.operation.eval left right) else map i

def initialMap (p q : Point FieldElement) : SlotMap
  | .x1 => some p.x
  | .y1 => some p.y
  | .z1 => some p.z
  | .x2 => some q.x
  | .y2 => some q.y
  | .z2 => some q.z
  | _ => none

def runPlan (map : SlotMap) (plan : List Stage) : Option SlotMap :=
  plan.foldlM applyMap map

theorem plan_values (p q : Point FieldElement) :
    ∃ out, runPlan (initialMap p q) stages = some out ∧
      out .x3 = some (calculate p q).x ∧ out .y3 = some (calculate p q).y ∧
      out .z3 = some (calculate p q).z := by
  let out := (runPlan (initialMap p q) stages).getD (initialMap p q)
  exact ⟨out, rfl, rfl, rfl, rfl⟩

def localsRegion (s : Arm64.State) : Region := regionSlice (stack s) 0 448

def keepPlatform (r : Nat) : Bool := r == 18

abbrev PlatformFrame := RegisterFrame keepPlatform

theorem arguments_keep (stage : Stage) :
    (arguments stage).all (preservesRegisters keepPlatform) = true := by
  rcases stage with ⟨_, _, a, b⟩
  cases a <;> cases b <;> rfl

theorem child_platform {op : Operation} {before after : Arm64.State} (h : ChildEffect op before after) :
    PlatformFrame before after :=
  ⟨fun r hr => h.preserved.regs r (by
    have n : r.toNat = 18 := beq_iff_eq.mp hr
    simp [Crypto.AES128CTR.ARM64.nativeSaved, n]), h.preserved.vectors,
    h.preserved.fpsr, h.preserved.threadPointer⟩

theorem branch_platform (stage : Stage) (offset : Nat) (s : Arm64.State) :
    PlatformFrame s (called stage offset s) := by
  let prep := runDecoded (arguments stage) s
  have initial := decoded_register_frame keepPlatform _ s (arguments_keep stage)
  have branch : PlatformFrame prep (called stage offset s) := by
    unfold called call
    rw [call_state]
    refine ⟨?_, rfl, rfl, rfl⟩
    intro r hr
    have index : r.toNat = 18 := beq_iff_eq.mp hr
    have eq : r = 18#5 := BitVec.eq_of_toNat_eq index
    subst r
    rfl
  exact initial.trans branch

structure BodyState {base : Word} (inv : Invocation base) (s : Arm64.State) (pc : Word) where
  pcAt : s.pc = pc
  live : s.status = .Running
  stackAt : s.sp = (stack inv.cpu).base
  destinationAt : s.readReg64 .x19 = (destination inv.cpu).base
  modulusAt : s.readReg64 .x28 = (modulus base).base
  b3At : s.readReg64 .x27 = (b3 base).base
  platform : PlatformFrame inv.cpu s
  loaded : ImagesLoaded base s.mem
  perms : ∀ p, s.mem.perm p = inv.cpu.mem.perm p
  readable : ∀ p n, inv.cpu.mem.canRead p n = true → s.mem.canRead p n = true
  readonly : ∀ p, ¬ (stack inv.cpu).Contains p → s.mem.cells p = inv.cpu.mem.cells p

private theorem block_readable {base : Word} (inv : Invocation base) {s : Arm64.State} {pc : Word}
    (h : BodyState inv s pc) {r : Region} (read : Readable r inv.cpu.mem) : Readable r s.mem := by
  intro p hp
  exact h.readable _ _ (read p hp)

private theorem block_writable {base : Word} (inv : Invocation base) {s : Arm64.State} {pc : Word}
    (h : BodyState inv s pc) {r : Region} (write : Writable r inv.cpu.mem) : Writable r s.mem := by
  intro p hp
  simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm, h.perms] using write p hp

def dataAddress {base : Word} (inv : Invocation base) : Operand → Word
  | .localSlot i => (slotRegion inv.cpu i).base
  | .b3 => (b3 base).base

private theorem data_pointer {base : Word} {inv : Invocation base} {s : Arm64.State} {pc : Word}
    (state : BodyState inv s pc) (op : Operand) :
    operandPointer s op = dataAddress inv op := by
  cases op
  · simp only [operandPointer, dataAddress, slotRegion, regionSlice, state.stackAt]
  · exact state.b3At

theorem operand_value {base : Word} (inv : Invocation base) {s : Arm64.State} {pc : Word}
    (h : BodyState inv s pc) (map : SlotMap) (view : LocalView inv.cpu s.mem map)
    (op : Operand) {v : FieldElement} (read : readMap map op = some v) :
    let value := ValueAt s.mem (dataAddress inv op)
    value < prime ∧ montgomeryDecode value = v := by
  cases op with
  | localSlot i => exact view i v read
  | b3 =>
    have same := read_limbs_eq (b3 base) inv.b3Valid 0 (by rfl)
      (fun p hp => h.readonly p (fun hs => inv.stackB3 _ ⟨hs, hp⟩))
    have numeric : ValueAt s.mem (b3 base).base = 0x1500005025 := by
      simp only [BitVec.add_zero] at same
      simpa [ValueAt] using (congrArg Words.value same).trans inv.b3Value
    change some 21 = some v at read
    simp only [Option.some.injEq] at read
    simp only [dataAddress, numeric, ← read]
    exact ⟨b3_reduced, b3_decodes⟩

theorem branch_unchanged (stage : Stage) (offset : Nat) (s : Arm64.State) :
    let t := called stage offset s
    t.mem = s.mem ∧ t.sp = s.sp ∧
      t.readReg64 .x0 = s.sp + BitVec.ofNat 64 stage.result.offset ∧
      t.readReg64 .x1 = operandPointer s stage.left ∧
      t.readReg64 .x2 = operandPointer s stage.right ∧
      t.readReg64 .x3 = s.readReg64 .x28 ∧
      t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x27 = s.readReg64 .x27 ∧
      t.readReg64 .x28 = s.readReg64 .x28 ∧ t.readReg64 .lr =
        s.pc + 20#64 := by
  unfold called call
  rw [call_state]
  have prep := arguments_effect stage s
  refine ⟨prep.memory, prep.stack, prep.output, prep.left, prep.right, prep.modulus,
    prep.savedOutput, prep.savedB3, prep.savedModulus, ?_⟩
  change (runDecoded (arguments stage) s).pc + 4#64 = _
  rw [prep.pc, BitVec.add_assoc]
  rfl

theorem body_stage {base : Word} (inv : Invocation base) {s : Arm64.State} {stage : Stage}
    {offset : Nat} {map mapNext : SlotMap} (site : Site stage offset)
    (state : BodyState inv s (base + BitVec.ofNat 64 (offset - 16)))
    (view : LocalView inv.cpu s.mem map) (updated : applyMap map stage = some mapNext) :
    let t := stageRun stage offset s
    let events := stageEvents stage offset s
    LinkedExecution (images base) s events t ∧
      events.length = 5 + childSteps stage.operation ∧
      BodyState inv t (base + BitVec.ofNat 64 (offset + 4)) ∧
      LocalView inv.cpu t.mem mapNext ∧
      (∀ p, ¬ (slotRegion inv.cpu stage.result).Contains p → t.mem.cells p = s.mem.cells p) ∧
      ChildEffect stage.operation (called stage offset s) t := by
  classical
  cases la : readMap map stage.left with
  | none => simp [applyMap, la] at updated
  | some a =>
    cases rb : readMap map stage.right with
    | none => simp [applyMap, la, rb] at updated
    | some b =>
      simp only [applyMap, la, rb] at updated
      change some (fun i => if i = stage.result then some (stage.operation.eval a b) else map i) = some mapNext at updated
      have map_eq := Option.some.inj updated
      subst mapNext
      let enter := called stage offset s
      let out := stageRun stage offset s
      have enterArgs := branch_unchanged stage offset s
      have left := operand_value inv state map view stage.left la
      have right := operand_value inv state map view stage.right rb
      have modSame : ∀ p, (modulus base).Contains p → s.mem.cells p = inv.cpu.mem.cells p :=
        fun p hp => state.readonly _ (fun hs => inv.stackModulus _ ⟨hs, hp⟩)
      have operandRead (op : Operand) : ReadBlock s.mem (dataAddress inv op) := by
        cases op with
        | localSlot i =>
          exact read_block inv.stackValid (block_readable inv state inv.stackRead) i.offset
            (Nat.le_trans (slot_fit i) (by change 448 ≤ 544; decide))
        | b3 => simpa [dataAddress] using
            read_block inv.b3Valid (block_readable inv state inv.b3Read) 0 (by rfl)
      have modValue : ValueAt s.mem (modulus base).base = prime := by
        have h := read_limbs_eq (modulus base) inv.modulusValid 0 (by change 32 ≤ 40; decide) modSame
        simp only [BitVec.add_zero] at h
        exact (congrArg Words.value h).trans inv.modulusValue
      have inverse : s.mem.read64 ((modulus base).base + 32#64) = 0xd838091dd2253531 := by
        rw [← inv.inverseValue]
        apply read64_eq_of_cells
        intro i
        apply modSame
        rw [show 32#64 = BitVec.ofNat 64 32 by rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ inv.modulusValid _ (by have := i.isLt; change 32 + i.val < 40; omega)
      obtain ⟨mem, sp, outPtr, aPtr, bPtr, mp, dst, pb3, pmod, link⟩ := enterArgs
      have outAddr : enter.readReg64 .x0 = (slotRegion inv.cpu stage.result).base :=
        outPtr.trans (by rw [state.stackAt]; rfl)
      have leftAddr := aPtr.trans (data_pointer state stage.left)
      have rightAddr := bPtr.trans (data_pointer state stage.right)
      have modulusAddr := mp.trans state.modulusAt
      have field : FieldAccess enter := by
        constructor
        · refine ⟨?_, ?_, ?_, ?_⟩
          · rw [mem, leftAddr]; exact operandRead _
          · rw [mem, rightAddr]; exact operandRead _
          · rw [mem, modulusAddr]
            simpa using read_block inv.modulusValid (block_readable inv state inv.modulusRead) 0 (by change 32 ≤ 40; decide)
          · rw [mem, outAddr]
            exact write_block inv.stackValid (block_writable inv state inv.stackWrite) stage.result.offset
              (Nat.le_trans (slot_fit _) (by change 448 ≤ 544; decide))
        · rw [mem, modulusAddr]; exact modValue
        · rw [mem, modulusAddr]
          exact caller_region_read _ _ inv.modulusValid (block_readable inv state inv.modulusRead) 32 8 (by rfl)
        · unfold Crypto.P256.ModMul.ARM64.inverse
          rw [mem, modulusAddr, inverse]
          rfl
        · rw [mem, leftAddr]; exact left.1
        · rw [mem, rightAddr]; exact right.1
      obtain ⟨path, count, effect⟩ := scalar_step stage offset site state.pcAt state.live state.loaded field
      obtain ⟨w, wrote, value⟩ := effect.memory
      rw [mem, outAddr] at wrote
      rw [mem, leftAddr, rightAddr] at value
      change w.value = stage.operation.residue (ValueAt s.mem (dataAddress inv stage.left))
        (ValueAt s.mem (dataAddress inv stage.right)) at value
      have frame (p : Word) (outside : ¬ (slotRegion inv.cpu stage.result).Contains p) :
          out.mem.cells p = s.mem.cells p := by
        rw [wrote]
        exact cells_preserved _ _ _ _ (by rfl) (slot_valid inv.stackValid _) outside
      have nextPC : out.pc = base + BitVec.ofNat 64 (offset + 4) := by
        rw [effect.returns, link, state.pcAt, BitVec.add_assoc, ← BitVec.ofNat_add]
        have enough := site.enough
        congr 2
        omega
      have preserved (r : BitVec 5) (saved : Crypto.AES128CTR.ARM64.nativeSaved r.toNat = true) :
          out.readReg64 (.gpr r) = enter.readReg64 (.gpr r) :=
        effect.preserved.regs r saved
      have calledLive : enter.status = .Running := (arguments_effect stage s).live.trans state.live
      refine ⟨path, count, ⟨nextPC, effect.live.trans calledLive,
        effect.stack.trans (sp.trans state.stackAt),
        (preserved 19#5 (by decide)).trans (dst.trans state.destinationAt),
        (preserved 28#5 (by decide)).trans (pmod.trans state.modulusAt),
        (preserved 27#5 (by decide)).trans (pb3.trans state.b3At),
        (state.platform.trans (branch_platform stage offset s)).trans (child_platform effect),
        fun i => path.keeps_code (state.loaded i),
        fun p => (path.keeps_permissions p).trans (state.perms p),
        fun p n read => wrote.symm ▸ writeWords_canRead _ _ _ _ _ _ (state.readable p n read),
        fun p outside => (frame p (fun hp => outside (slot_inside inv.stackValid _ _ hp))).trans (state.readonly p outside)⟩,
        ?_, frame, effect⟩
      intro i v wanted
      by_cases here : i = stage.result
      · subst i
        simp only [if_true] at wanted
        have expect := Option.some.inj wanted
        have readback : slotValue inv.cpu out.mem stage.result = w.value := by
          unfold slotValue ValueAt
          rw [wrote, limbs_written]
        rw [readback, value]
        exact ⟨residue_reduced .., (montgomery_residue _ _ _ right.1).trans (by rw [left.2, right.2, expect])⟩
      · simp only [if_neg here] at wanted
        have readback : slotValue inv.cpu out.mem i = slotValue inv.cpu s.mem i := by
          unfold slotValue ValueAt
          rw [wrote, other_limbs inv.stackValid (Ne.symm here)]
        rw [readback]
        exact view _ _ wanted

end Discv5.Imported.Secp256k1PointAdd.ARM64
