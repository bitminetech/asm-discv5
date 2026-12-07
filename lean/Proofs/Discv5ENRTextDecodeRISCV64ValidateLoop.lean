import Proofs.Discv5ENRTextDecodeRISCV64ValidateByte
import Proofs.Discv5ENRTextDecodeRISCV64Arithmetic

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView)

def validationGuard (s : Machine) (base index length : Address) : Machine :=
  let stage := put s .nextPC (base+118#64)
  if length.toNat ≤ index.toNat then put (put stage .nextPC (base+174#64)) .PC (base+174#64)
  else put stage .PC (base+118#64)

structure ValidationGuardGrant (p : Placement) (s : Machine) (base index length : Address) : Prop where
  cursor : Cursor p base 40 s
  counter : GPR.x6.get s = some index
  lengthReg : GPR.x19.get s = some length
  aligned : Sail.BitVec.access (base+174#64) 0 = 0#1
  compressed : let stage := put s .nextPC (base+118#64)
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage

theorem validation_guard {p : Placement} {s : Machine} {base index length : Address}
    (h : ValidationGuardGrant p s base index length) :
    (retireWithin base).run s = .ok true (validationGuard s base index length) := by
  have dst : sitePC base 40 + (60#13).signExtend 64 = base+174#64 := by
    change base + 114#64 + 60#64 = _
    rw [BitVec.add_assoc]
    rfl
  have fall : sitePC base 40 + BitVec.ofNat 64 (siteAt 40).encoding.width = base+118#64 := by
    change base + 114#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (sitePC base 40 + (60#13).signExtend 64) 0 = 0#1 := by
    rw [dst]
    exact h.aligned
  have enabled : let stage := put s .nextPC (sitePC base 40 + BitVec.ofNat 64 (siteAt 40).encoding.width)
      (currentlyEnabled .Ext_Zca).run stage = .ok true stage := by
    rw [fall]
    exact h.compressed
  have step := branch_at 40 .notBelow .x6 .x19 (60#13) index length h.cursor rfl h.counter h.lengthReg aligned enabled
  dsimp only at step
  rw [dst,fall] at step
  unfold validationGuard
  by_cases endOfInput : length.toNat ≤ index.toNat
  · simpa only [Guard.test,endOfInput,decide_true,if_true] using step
  · simpa only [Guard.test,endOfInput,decide_false,Bool.false_eq_true,if_false] using step

theorem validation_guard_keeps (s : Machine) (base index length : Address) (r : GPR) :
    r.get (validationGuard s base index length) = r.get s := by
  unfold validationGuard
  split <;> simp only [GPR.get_pc,GPR.get_next]

theorem validation_guard_mem (s : Machine) (base index length : Address) :
    (validationGuard s base index length).mem = s.mem := by
  unfold validationGuard
  split <;> rfl

theorem validation_guard_pc (s : Machine) (base index length : Address) :
    (validationGuard s base index length).regs.get? .PC =
      some (if length.toNat ≤ index.toNat then base+174#64 else base+118#64) := by
  unfold validationGuard
  split <;> simp only [*] <;> exact read_put _ _ _

def validationAddress (s : Machine) (base index length text : Address) :=
  linear (validationGuard s base index length) .x7 (text + index) (base+122#64)

def validationLoad (s : Machine) (base index length text : Address) (byte : BitVec 8) :=
  linear (validationAddress s base index length text) .x7 (byte.zeroExtend 64) (base+126#64)

def validationCounter (s : Machine) (base index length text : Address) (byte : BitVec 8) :=
  linear (validationLoad s base index length text byte) .x6 (index+1#64) (base+128#64)

structure ValidationBodyGrant (p : Placement) (s : Machine) (base index length text : Address) : Prop where
  guard : ValidationGuardGrant p s base index length
  add : ExecutionBoundary p (validationGuard s base index length) base
  pointer : GPR.x9.get s = some text
  load : ExecutionBoundary p (validationAddress s base index length text) base
  read : ReadBoundary p (put (validationAddress s base index length text) .nextPC (base+126#64)) (text + index) 1
  counter : ExecutionBoundary p
    (validationLoad s base index length text ((codeView p s).byteAt (text + index))) base

def validationHeadTrace (base address : Address) : List PublicAccess :=
  pcEvents base [114,118] ++ [dataReadEvent base 122 address 1,pcEvent base 126]

theorem validation_fetch_observed {p : Placement} {s : Machine} {base index length text : Address}
    (h : ValidationBodyGrant p s base index length text) (inside : index.toNat < length.toNat) :
    ObservedSteps base s (validationHeadTrace base (text + index))
      (validationCounter s base index length text ((codeView p s).byteAt (text + index))) := by
  let a := validationGuard s base index length
  let b := validationAddress s base index length text
  let value := (codeView p s).byteAt (text + index)
  let c := validationLoad s base index length text value
  have first := validation_guard h.guard
  have apc : a.regs.get? .PC = some (sitePC base 41) := by
    have pc := validation_guard_pc s base index length
    rw [if_neg (by omega)] at pc
    exact pc
  have pointer := (validation_guard_keeps s base index length .x9).trans h.pointer
  have ix := (validation_guard_keeps s base index length .x6).trans h.guard.counter
  have second := binary_at 41 .add .x9 .x6 .x7 text index ⟨h.add,apc⟩ rfl pointer ix
  have bpc : b.regs.get? .PC = some (sitePC base 42) := read_put _ _ _
  have addr : GPR.x7.get (put b .nextPC (base+126#64)) = some (text + index) :=
    (GPR.get_next _ _ _).trans (linear_get_same _ _ _ _ (by decide))
  have read := loadByte_from_grant h.read .x7 0 addr (BitVec.add_zero _)
  have mem : b.mem = s.mem := (linear_memory _ _ _ _).trans (validation_guard_mem _ _ _ _)
  have byte : (codeView p (put b .nextPC (base+126#64))).byteAt (text + index) = value := by
    unfold value codeView Discv5.Copy.RISCV64.virtualMemory
    change _ = _
    rw [show (put b .nextPC (base+126#64)).mem = s.mem from mem]
  rw [byte] at read
  have readPC : sitePC base 42 + BitVec.ofNat 64 (siteAt 42).encoding.width = base+126#64 := by
    change base + 122#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have third := byte_load_at 42 .x7 .x7 0 value ⟨h.load,bpc⟩ rfl (by
    change (vmem_read GPR.x7.index (0#64) 1 (.Load .Data) false false false).run _ = _
    rw [readPC]
    exact read)
  have cpc : c.regs.get? .PC = some (sitePC base 43) := read_put _ _ _
  have ix' : GPR.x6.get c = some index :=
    (linear_get_other _ _ _ _ _ (by decide)).trans ((linear_get_other _ _ _ _ _ (by decide)).trans ix)
  have fourth := addi_at 43 .x6 .x6 1 index ⟨h.counter,cpc⟩ rfl ix'
  have second' : (retireWithin base).run a = .ok true b := by
    have pc : sitePC base 41 + BitVec.ofNat 64 (siteAt 41).encoding.width = base+122#64 := by
      change base + 118#64 + 4#64 = _
      rw [BitVec.add_assoc]
      rfl
    dsimp only at second
    rw [pc] at second
    exact second
  have third' : (retireWithin base).run b = .ok true c := by
    dsimp only at third
    rw [readPC] at third
    exact third
  have fourth' : (retireWithin base).run c =
      .ok true (validationCounter s base index length text value) := by
    have pc : sitePC base 43 + BitVec.ofNat 64 (siteAt 43).encoding.width = base+128#64 := by
      change base + 126#64 + 2#64 = _
      rw [BitVec.add_assoc]
      rfl
    dsimp only at fourth
    rw [pc] at fourth
    exact fourth
  have w1 := one_plain 40 h.guard.cursor.ordinary h.guard.cursor.pc first rfl
  have w2 := one_plain 41 h.add apc second' rfl
  have w3 := one_observed 42 h.load bpc third'
  have address : GPR.x7.get b = some (text + index) :=
    (GPR.get_next b .x7 (base+126#64)).symm.trans addr
  have event := scalar_read_event (s:=b) (base:=base) (i:=42) (src:=.x7) (dst:=GPR.x7.index)
    (imm:=0#12) (width:=1) (unsigned:=true) rfl address
  change scalarAccess b (sitePC base 42) (siteAt 42).encoding.width (siteAt 42).scalar =
    dataReadEvent base 122 ((text + index) + 0#64) 1 at event
  rw [BitVec.add_zero] at event
  rw [event] at w3
  have w4 := one_plain 43 h.counter cpc fourth' rfl
  exact w1.append (w2.append (w3.append w4))

theorem validation_fetch_byte {p : Placement} {s : Machine} {base index length text : Address}
    (h : ValidationBodyGrant p s base index length text) (inside : index.toNat < length.toNat) :
    RunsFor base 4 s (validationCounter s base index length text ((codeView p s).byteAt (text + index))) :=
  (validation_fetch_observed h inside).monitored

def validationByte (p : Placement) (s : Machine) (text index : Address) : BitVec 8 :=
  (codeView p s).byteAt (text + index)

def afterValidationByte (p : Placement) (s : Machine) (base index length text : Address) : Machine :=
  let byte := validationByte p s text index
  classified (validationCounter s base index length text byte) base byte

theorem validation_iteration_counter (p : Placement) (s : Machine) (base index length text : Address) :
    GPR.x6.get (afterValidationByte p s base index length text) = some (index+1#64) := by
  unfold afterValidationByte
  rw [classified_keeps _ _ _ _ (by decide) (by decide) (by decide)]
  exact linear_get_same _ _ _ _ (by decide)

theorem validation_iteration_keeps (p : Placement) (s : Machine) (base index length text : Address)
    (r : GPR) (counter : r ≠ .x6) (loaded : r ≠ .x7) (literal : r ≠ .x17)
    (scratch : r ≠ .x28) (limit : r ≠ .x29) :
    r.get (afterValidationByte p s base index length text) = r.get s := by
  unfold afterValidationByte
  rw [classified_keeps _ _ _ _ literal scratch limit]
  have a := validation_guard_keeps s base index length r
  have b : r.get (validationAddress s base index length text) = r.get s :=
    (linear_get_other _ _ _ _ _ loaded).trans a
  have c : r.get (validationLoad s base index length text (validationByte p s text index)) = r.get s :=
    (linear_get_other _ _ _ _ _ loaded).trans b
  exact (linear_get_other _ _ _ _ _ counter).trans c

theorem validation_iteration {p : Placement} {s : Machine} {base index length text : Address}
    (body : ValidationBodyGrant p s base index length text)
    (inside : index.toNat < length.toNat)
    (classifier : ClassifierGrant p
      (validationCounter s base index length text (validationByte p s text index)) base
      (validationByte p s text index)) :
    let byte := validationByte p s text index
    let final := afterValidationByte p s base index length text
    ∃ steps ≤ 17, RunsFor base steps s final ∧ final.mem = s.mem ∧
      final.regs.get? .PC = some (if (alphabet byte).isSome then base+114#64 else base+326#64) := by
  intro byte final
  have loaded := validation_fetch_byte body inside
  obtain ⟨steps,bound,run,mem,pc⟩ := classify_byte classifier
  have m0 := validation_guard_mem s base index length
  have m1 : (validationAddress s base index length text).mem = s.mem :=
    (linear_memory _ _ _ _).trans m0
  have m2 : (validationLoad s base index length text byte).mem = s.mem :=
    (linear_memory _ _ _ _).trans m1
  have m3 : (validationCounter s base index length text byte).mem = s.mem :=
    (linear_memory _ _ _ _).trans m2
  exact ⟨4 + steps,by omega,loaded.trans run,mem.trans m3,pc⟩

def validationLoopTrace (base : Address) : Address → List (BitVec 8) → List PublicAccess
  | _, [] => [pcEvent base 114]
  | p, byte :: rest =>
    pcEvents base [114,118] ++ [dataReadEvent base 122 p 1,pcEvent base 126] ++
      validationClassTrace base byte ++
      if (alphabet byte).isSome then validationLoopTrace base (p+1#64) rest else []

theorem validation_iteration_observed {p : Placement} {s : Machine} {base index length text : Address}
    (body : ValidationBodyGrant p s base index length text)
    (inside : index.toNat < length.toNat)
    (classifier : ClassifierGrant p
      (validationCounter s base index length text (validationByte p s text index)) base
      (validationByte p s text index)) :
    ObservedSteps base s
      (validationHeadTrace base (text + index) ++ validationClassTrace base (validationByte p s text index))
      (afterValidationByte p s base index length text) :=
  (validation_fetch_observed body inside).append (classify_byte_observed classifier)

/-- Ordinary mapped input and instruction grants along the validation loop. A
continuation is needed only for a reference-valid character. -/
inductive ValidationScanGrant (p : Placement) (base length text : Address) :
    Machine → Address → List (BitVec 8) → Prop where
  | done {s index} (guard : ValidationGuardGrant p s base index length)
      (exhausted : length.toNat ≤ index.toNat) :
      ValidationScanGrant p base length text s index []
  | next {s index byte tail} (inside : index.toNat < length.toNat)
      (body : ValidationBodyGrant p s base index length text)
      (observed : validationByte p s text index = byte)
      (classifier : ClassifierGrant p (validationCounter s base index length text byte) base byte)
      (rest : (alphabet byte).isSome = true →
        ValidationScanGrant p base length text (afterValidationByte p s base index length text)
          (index+1#64) tail) :
      ValidationScanGrant p base length text s index (byte :: tail)

theorem validation_scan_preserves {p : Placement} {s : Machine} {base index length text : Address}
    {bytes : List (BitVec 8)} {Inv : Machine → Prop}
    (entry : ValidationScanGrant p base length text s index bytes) (initial : Inv s)
    (guardPreserves : ∀ t k, Inv t → Inv (validationGuard t base k length))
    (bodyPreserves : ∀ t k, Inv t → Inv (afterValidationByte p t base k length text)) :
    ∃ steps ≤ 17 * bytes.length + 1, ∃ final, RunsFor base steps s final ∧ final.mem = s.mem ∧
      GPR.x10.get final = GPR.x10.get s ∧ final.regs.get? .PC = some
        (if (bytes.mapM alphabet).isSome then base+174#64 else base+326#64) ∧ Inv final ∧
      ObservedSteps base s (validationLoopTrace base (text + index) bytes) final := by
  induction entry with
  | @done current offset guard exhausted =>
    have run := validation_guard guard
    have pc := validation_guard_pc current base offset length
    rw [if_pos exhausted] at pc
    exact ⟨1,by decide,_,.snoc (.done _) run,validation_guard_mem _ _ _ _,validation_guard_keeps _ _ _ _ .x10,pc,guardPreserves _ _ initial,one_plain 40 guard.cursor.ordinary guard.cursor.pc run rfl⟩
  | @next s index byte tail inside body observed classifier _ ih =>
    have actual : ClassifierGrant p
        (validationCounter s base index length text (validationByte p s text index)) base
        (validationByte p s text index) := by
      rw [observed]
      exact classifier
    obtain ⟨steps,bound,run,mem,pc⟩ := validation_iteration body inside actual
    rw [observed] at pc
    have trace := validation_iteration_observed body inside actual
    rw [observed] at trace
    have status := validation_iteration_keeps p s base index length text .x10
      (by decide) (by decide) (by decide) (by decide) (by decide)
    cases h : alphabet byte with
    | none =>
      have dst : (afterValidationByte p s base index length text).regs.get? .PC = some (base+326#64) := by
        simpa only [h,Option.isSome_none,Bool.false_eq_true,if_false] using pc
      have all : ((byte :: tail).mapM alphabet).isSome = false := by
        simp [List.mapM_cons,h]
      rw [if_neg (by rw [all]; decide)]
      exact ⟨steps,by simp only [List.length_cons]; omega,_,run,mem,status,dst,bodyPreserves _ _ initial,by
        have falseTest : (alphabet byte).isSome = false := by rw [h]; rfl
        simpa only [validationLoopTrace,validationHeadTrace,falseTest,Bool.false_eq_true,if_false,List.append_nil,
          List.append_assoc] using trace⟩
    | some value =>
      obtain ⟨steps',bound',final,run',mem',status',pc',inv,tailTrace⟩ := ih (by simp [h]) (bodyPreserves _ _ initial)
      have all : ((byte :: tail).mapM alphabet).isSome = (tail.mapM alphabet).isSome := by
        cases ht : tail.mapM alphabet <;> simp [List.mapM_cons,h,ht]
      rw [all]
      exact ⟨steps + steps',by simp only [List.length_cons]; omega,final,run.trans run',mem'.trans mem,status'.trans status,pc',inv,by
        have trueTest : (alphabet byte).isSome = true := by rw [h]; rfl
        rw [← BitVec.add_assoc] at tailTrace
        simpa only [validationLoopTrace,validationHeadTrace,trueTest,if_true,List.append_assoc] using trace.append tailTrace⟩

theorem validation_scan {p : Placement} {s : Machine} {base index length text : Address}
    {bytes : List (BitVec 8)} (entry : ValidationScanGrant p base length text s index bytes) :
    ∃ steps ≤ 17 * bytes.length + 1, ∃ final, RunsFor base steps s final ∧ final.mem = s.mem ∧
      GPR.x10.get final = GPR.x10.get s ∧ final.regs.get? .PC = some
        (if (bytes.mapM alphabet).isSome then base+174#64 else base+326#64) := by
  obtain ⟨steps,bound,final,run,mem,status,pc,_,_⟩ :=
    validation_scan_preserves (Inv:=fun _ => True) entry trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  exact ⟨steps,bound,final,run,mem,status,pc⟩

end Discv5.ENRTextDecode.RISCV64
