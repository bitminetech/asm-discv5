import ImportedProofs.Secp256k1PointMul.ARM64.DoubleCall

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline
open Crypto.HMACSHA256 (disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Secp256k1PointDouble (Valid)
open Secp256k1PointAdd (Adds)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def addScope (base : Word) (s : Arm64.State) := Secp256k1PointAdd.ARM64.scopeAt (addBase base) s

abbrev candidate (s : Arm64.State) := localRegion s .candidate
abbrev basePoint (s : Arm64.State) := localRegion s .base

open Secp256k1PointAdd.ARM64 (Input)

def argumentRegion (s : Arm64.State) : Input → Region
  | .first => accumulator s
  | .second => basePoint s

theorem argument_slot (s : Arm64.State) (input : Input) :
    argumentRegion s input = localRegion s (match input with | .first => .accumulator | .second => .base) := by
  cases input <;> rfl

structure AddReady {base : Word} (inv : Invocation base) (s : Arm64.State) : Prop where
  active : Active inv s
  pc : s.pc = addBase base
  lr : s.readReg64 .lr = base + 0xbc#64
  src : ∀ i, s.readReg64 i.register = (argumentRegion inv.cpu i).base
  dst : s.readReg64 .x0 = (candidate inv.cpu).base
  reduced : ∀ i, Reduced s.mem (argumentRegion inv.cpu i).base
  point : ∀ i, Valid (pointAt s.mem (argumentRegion inv.cpu i).base)

theorem AddReady.viewSrc {base : Word} {inv : Invocation base} {s : Arm64.State}
    (h : AddReady inv s) (i : Input) :
    Secp256k1PointAdd.ARM64.source (view (addScope base s) s) i = argumentRegion inv.cpu i := by
  have extent : (argumentRegion inv.cpu i).bytes = 96 := by cases i <;> rfl
  change (⟨(view (addScope base s) s).readReg64 i.register, 96⟩ : Region) = _
  rw [view_reg, h.src i, ← extent]

theorem AddReady.viewDst {base : Word} {inv : Invocation base} {s : Arm64.State}
    (h : AddReady inv s) :
    Secp256k1PointAdd.ARM64.destination (view (addScope base s) s) = candidate inv.cpu := by
  exact congrArg (fun p => (⟨p, 96⟩ : Region)) (view_reg _ _ _ |>.trans h.dst)

theorem AddReady.viewStack {base : Word} {inv : Invocation base} {s : Arm64.State}
    (h : AddReady inv s) :
    Secp256k1PointAdd.ARM64.stack (view (addScope base s) s) = childStack inv.cpu 544 := by
  unfold Secp256k1PointAdd.ARM64.stack
  rw [view_sp]
  exact add_stack_shape h.active

theorem add_scope_eq (base : Word) (s : Arm64.State) :
    Secp256k1PointAdd.ARM64.scopeAt (addBase base) (view (addScope base s) s) =
      addScope base s := by
  unfold addScope Secp256k1PointAdd.ARM64.scopeAt Secp256k1PointAdd.ARM64.source
    Secp256k1PointAdd.ARM64.destination Secp256k1PointAdd.ARM64.stack
  simp only [view_reg, view_sp]

private theorem baseAligned {base : Word} {inv : Invocation base} {s : Arm64.State}
    (h : AddReady inv s) : base.toNat % 4 = 0 := by
  have valid := (codeLoaded_iff.mp (h.active.loaded .wrapper)).1
  exact valid

noncomputable def addInvocation {base : Word} {inv : Invocation base} {s : Arm64.State}
    (h : AddReady inv s) : Secp256k1PointAdd.ARM64.Invocation (addBase base) := by
  let sc := addScope base s
  let small := view sc s
  have scEq := add_scope_eq base s
  have src := h.viewSrc
  have dst := h.viewDst
  have stk := h.viewStack
  have memStack := child_stack_inside inv.stackValid (by decide : 544 ≤ 544)
  have memResult := local_inside inv.stackValid Local.candidate
  have regStack : ∀ p, (childStack inv.cpu 544).Contains p → sc.exclusive p := by
    intro p hp
    change (Secp256k1PointAdd.ARM64.scopeAt (addBase base) small).exclusive p
    exact Or.inl (stk.symm ▸ hp)
  have regResult : ∀ p, (candidate inv.cpu).Contains p → sc.exclusive p := by
    intro p hp
    change (Secp256k1PointAdd.ARM64.scopeAt (addBase base) small).exclusive p
    exact Or.inr (dst.symm ▸ hp)
  have readFinite (r : Region) (held : ∀ p, r.Contains p → sc.protected p)
      (read : Readable r s.mem) : Readable r small.mem :=
    fun p hp => restrict_byte_read (held p hp) (read p hp)
  have writeFinite (r : Region) (held : ∀ p, r.Contains p → sc.exclusive p)
      (write : Writable r s.mem) : Writable r small.mem :=
    fun p hp => restrict_byte_write (held p hp) (write p hp)
  have mod := add_modulus base
  have b3Eq : Secp256k1PointAdd.ARM64.b3 (addBase base) = b3 base := rfl
  have disjointArgs (i : Input) : (candidate inv.cpu).Disjoint (argumentRegion inv.cpu i) := by
    rw [argument_slot]
    exact local_disjoint inv.stackValid (by cases i <;> decide)
  have memArg (i : Input) (p : Word) :
      (argumentRegion inv.cpu i).Contains p → (stack inv.cpu).Contains p := by
    rw [argument_slot]
    exact local_inside inv.stackValid _ p
  have srcReduced (i : Input) : Reduced small.mem (Secp256k1PointAdd.ARM64.source small i).base := by
    rw [src i]
    change Reduced (view sc s).mem (argumentRegion inv.cpu i).base
    exact ⟨by simpa only [value_view] using (h.reduced i).x,
      by simpa only [value_view] using (h.reduced i).y,
      by simpa only [value_view] using (h.reduced i).z⟩
  refine {
    cpu := small
    pc := h.pc
    live := h.active.live
    loaded := ?_
    codeValid := fun i => inv.codeValid (.add i)
    stackValid := stk.symm ▸ child_stack_valid inv.stackValid (by decide)
    inputValid := ?_
    outputValid := dst.symm ▸ local_valid inv.stackValid .candidate
    modulusValid := mod.symm ▸ field_modulus_valid inv
    b3Valid := b3Eq.symm ▸ inv.b3Valid
    aligned := h.active.aligned
    returnAligned := ?_
    inputAligned := ?_
    outputAligned := dst.symm ▸ local_aligned inv .candidate
    modulusAligned := mod.symm ▸ field_modulus_aligned inv
    b3Aligned := b3Eq.symm ▸ inv.b3Aligned
    returnOutside := ?_
    compatible := ?_
    stackInput := ?_
    stackOutput := ?_
    stackCode := ?_
    stackModulus := ?_
    stackB3 := ?_
    outputCode := ?_
    outputModulus := ?_
    outputB3 := ?_
    inputRead := ?_
    stackRead := ?_
    stackWrite := ?_
    outputWrite := ?_
    modulusRead := ?_
    b3Read := ?_
    modulusValue := ?_
    inverseValue := ?_
    b3Value := ?_
    xReduced := fun i => (srcReduced i).x
    yReduced := fun i => (srcReduced i).y
    zReduced := fun i => (srcReduced i).z
    point := ?_
    permissions := scEq.symm ▸ view_scoped sc s.mem
  }
  · intro i
    have loaded : (Secp256k1PointAdd.ARM64.images (addBase base) i).CodeLoaded s.mem :=
      h.active.loaded (.add i)
    apply code_view loaded
    rw [Secp256k1PointAdd.ARM64.image_bytes, Secp256k1PointAdd.ARM64.image_base]
    intro off fits
    exact Or.inl (Or.inl ⟨i, caller_region_contains_offset _ (inv.codeValid (.add i)) _ fits⟩)
  · intro i
    rw [src i, argument_slot]
    exact local_valid inv.stackValid _
  · rw [view_reg, h.lr]
    exact aligned_delta (baseAligned h) (by decide)
  · intro i
    rw [src i, argument_slot]
    exact local_aligned inv _
  · intro i
    rw [view_reg, h.lr]
    exact add_return_outside base i
  · intro i
    rw [dst, src i]
    exact Or.inr (disjointArgs i)
  · intro i
    rw [stk, src i, argument_slot]
    exact child_stack_disjoint inv.stackValid (by decide) _
  · rw [stk, dst]
    exact child_stack_disjoint inv.stackValid (by decide) .candidate
  · intro i
    rw [stk]
    exact disjoint_subsets (inv.stackCode (.add i)) memStack (fun _ h => h)
  · rw [stk, mod]
    exact disjoint_subsets inv.stackModulus memStack (field_modulus_inside inv)
  · rw [stk, b3Eq]
    exact disjoint_subsets inv.stackB3 memStack (fun _ h => h)
  · intro i
    rw [dst]
    exact disjoint_subsets (inv.stackCode (.add i)) memResult (fun _ h => h)
  · rw [dst, mod]
    exact disjoint_subsets inv.stackModulus memResult (field_modulus_inside inv)
  · rw [dst, b3Eq]
    exact disjoint_subsets inv.stackB3 memResult (fun _ h => h)
  · intro i
    rw [src i]
    apply readFinite
    · intro p hp
      exact Or.inl (Or.inr (Or.inr (Or.inr ⟨⟨i, (src i).symm ▸ hp⟩, fun overlap =>
        disjointArgs i p ⟨dst ▸ overlap, hp⟩⟩)))
    · exact fun p hp => h.active.read inv.stackRead p (memArg i p hp)
  · rw [stk]
    exact readFinite _ (fun p hp => Or.inr (regStack p hp)) (fun p hp =>
      h.active.read inv.stackRead p (memStack p hp))
  · rw [stk]
    exact writeFinite _ regStack (fun p hp => h.active.write inv.stackWrite p (memStack p hp))
  · rw [dst]
    exact writeFinite _ regResult (fun p hp => h.active.write inv.stackWrite p (memResult p hp))
  · rw [mod]
    exact readFinite _ (fun p hp => Or.inl (Or.inr (Or.inl (mod.symm ▸ hp)))) (fun p hp =>
      h.active.read inv.modulusRead p (field_modulus_inside inv p hp))
  · rw [b3Eq]
    exact readFinite _ (fun _ hp => Or.inl (Or.inr (Or.inr (Or.inl (b3Eq.symm ▸ hp)))))
      (h.active.read inv.b3Read)
  · rw [mod]
    exact (value_view _ _ _).trans (modulus_active_value h.active)
  · rw [mod, view_mem, restricted_read64]
    exact inverse_active_value h.active
  · rw [b3Eq]
    exact (value_view _ _ _).trans (b3_active_value h.active)
  · intro i
    rw [src i]
    change Valid (pointAt (view sc s).mem (argumentRegion inv.cpu i).base)
    simpa only [point_view] using h.point i

structure AddEffect {base : Word} {inv : Invocation base} {s : Arm64.State}
    (ready : AddReady inv s) (events : List InstructionObservation) (out : Arm64.State) : Prop where
  run : LinkedExecution (images base) s events out
  active : Active inv out
  pc : out.pc = base + 0xbc#64
  registers : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  platform : out.readReg64 .x18 = s.readReg64 .x18
  output : Adds (pointAt s.mem (accumulator inv.cpu).base) (pointAt s.mem (basePoint inv.cpu).base)
    (pointAt out.mem (candidate inv.cpu).base)
  reduced : Reduced out.mem (candidate inv.cpu).base
  frame : ∀ p, ¬ (childStack inv.cpu 544).Contains p → ¬ (candidate inv.cpu).Contains p →
    out.mem.cells p = s.mem.cells p
  observed : ∃ small, Secp256k1PointAdd.ARM64.SerialEffect (addInvocation ready) events small

theorem add_call {base : Word} {inv : Invocation base} {s : Arm64.State} (ready : AddReady inv s) :
    ∃ events out, AddEffect ready events out := by
  let child := addInvocation ready
  let sc := addScope base s
  obtain ⟨events, small, proof⟩ := Secp256k1PointAdd.ARM64.execute_serial child
  obtain ⟨out, restored, eq, frame⟩ := restore_linked_path proof.run s (by rfl)
  have branch := embed_add restored
  have fullFrame (p : Word) (stackAway : ¬ (childStack inv.cpu 544).Contains p)
      (outputAway : ¬ (candidate inv.cpu).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply frame p
    intro hit
    change (Secp256k1PointAdd.ARM64.stack s).Contains p ∨
      (Secp256k1PointAdd.ARM64.destination s).Contains p at hit
    rw [add_stack_shape ready.active] at hit
    rcases hit with hs | ho
    · exact stackAway hs
    · apply outputAway
      simpa only [Secp256k1PointAdd.ARM64.destination, ready.dst] using ho
  have keepMemory (p : Word) (away : ¬ (stack inv.cpu).Contains p) :
      out.mem.cells p = s.mem.cells p :=
    fullFrame p (fun hit => away (child_stack_inside inv.stackValid (by decide) p hit))
      (fun hit => away (local_inside inv.stackValid .candidate p hit))
  have live : out.status = .Running := by
    have h := proof.returned.live
    rwa [eq, view_live] at h
  have sp : out.sp = s.sp := by
    have h := proof.returned.sp
    rw [eq, view_sp] at h
    exact h
  have pc : out.pc = base + 0xbc#64 := by
    have h := proof.returned.pc
    rw [eq, view_pc] at h
    exact h.trans ready.lr
  have reg (i : Fin 12) : out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val) := by
    have h := proof.returned.registers i
    rw [eq, view_reg] at h
    exact h
  have platform : out.readReg64 .x18 = s.readReg64 .x18 := by
    have h := proof.returned.platform.regs 18 (by rfl)
    rw [eq, view_reg] at h
    exact h
  have outAddr : (Secp256k1PointAdd.ARM64.destination child.cpu).base = (candidate inv.cpu).base :=
    congrArg Region.base ready.viewDst
  have inAddr (i : Input) : (Secp256k1PointAdd.ARM64.source child.cpu i).base =
      (argumentRegion inv.cpu i).base :=
    congrArg Region.base (ready.viewSrc i)
  have reduced : Reduced small.mem (candidate inv.cpu).base := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [← outAddr] using proof.output.reducedX
    · simpa only [← outAddr] using proof.output.reducedY
    · simpa only [← outAddr] using proof.output.reducedZ
  rw [eq] at reduced
  have output := proof.output.adds
  change Adds (pointAt (view sc s).mem (Secp256k1PointAdd.ARM64.source child.cpu .first).base)
    (pointAt (view sc s).mem (Secp256k1PointAdd.ARM64.source child.cpu .second).base)
    (pointAt small.mem (Secp256k1PointAdd.ARM64.destination child.cpu).base) at output
  rw [inAddr .first, inAddr .second, outAddr, eq, point_view, point_view, point_view] at output
  refine ⟨events, out, ⟨branch, ready.active.advance branch live sp keepMemory, pc, reg, platform, output,
    ⟨?_, ?_, ?_⟩, fullFrame, ⟨small, proof⟩⟩⟩
  · simpa only [value_view] using reduced.x
  · simpa only [value_view] using reduced.y
  · simpa only [value_view] using reduced.z

end Discv5.Imported.Secp256k1PointMul.ARM64
