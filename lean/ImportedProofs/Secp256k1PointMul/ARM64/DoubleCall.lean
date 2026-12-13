import ImportedProofs.Secp256k1PointMul.ARM64.ChildGeometry

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline
open Crypto.HMACSHA256 (disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Secp256k1PointDouble (Doubles Valid)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def doubleScope (base : Word) (s : Arm64.State) := Secp256k1PointDouble.ARM64.scopeAt (doubleBase base) s

abbrev accumulator (s : Arm64.State) := localRegion s .accumulator

structure DoubleReady {base : Word} (inv : Invocation base) (s : Arm64.State) : Prop where
  active : Active inv s
  pc : s.pc = doubleBase base
  lr : s.readReg64 .lr = base + 0xac#64
  src : s.readReg64 .x1 = (accumulator inv.cpu).base
  dst : s.readReg64 .x0 = (accumulator inv.cpu).base
  reduced : Reduced s.mem (accumulator inv.cpu).base
  point : Valid (pointAt s.mem (accumulator inv.cpu).base)

theorem DoubleReady.viewSrc {base : Word} {inv : Invocation base} {s : Arm64.State}
    (h : DoubleReady inv s) :
    Secp256k1PointDouble.ARM64.source (view (doubleScope base s) s) = accumulator inv.cpu := by
  exact congrArg (fun p => (⟨p, 96⟩ : Region)) (view_reg _ _ _ |>.trans h.src)

theorem DoubleReady.viewDst {base : Word} {inv : Invocation base} {s : Arm64.State}
    (h : DoubleReady inv s) :
    Secp256k1PointDouble.ARM64.destination (view (doubleScope base s) s) = accumulator inv.cpu := by
  exact congrArg (fun p => (⟨p, 96⟩ : Region)) (view_reg _ _ _ |>.trans h.dst)

theorem DoubleReady.viewStack {base : Word} {inv : Invocation base} {s : Arm64.State}
    (h : DoubleReady inv s) :
    Secp256k1PointDouble.ARM64.stack (view (doubleScope base s) s) = childStack inv.cpu 384 := by
  unfold Secp256k1PointDouble.ARM64.stack
  rw [view_sp]
  exact double_stack_shape h.active

theorem double_scope_eq (base : Word) (s : Arm64.State) :
    Secp256k1PointDouble.ARM64.scopeAt (doubleBase base) (view (doubleScope base s) s) =
      doubleScope base s := by
  unfold doubleScope Secp256k1PointDouble.ARM64.scopeAt Secp256k1PointDouble.ARM64.source
    Secp256k1PointDouble.ARM64.destination Secp256k1PointDouble.ARM64.stack
  simp only [view_reg, view_sp]

private theorem baseAligned {base : Word} {inv : Invocation base} {s : Arm64.State}
    (h : DoubleReady inv s) : base.toNat % 4 = 0 := by
  have valid := (codeLoaded_iff.mp (h.active.loaded .wrapper)).1
  exact valid

noncomputable def doubleInvocation {base : Word} {inv : Invocation base} {s : Arm64.State}
    (h : DoubleReady inv s) : Secp256k1PointDouble.ARM64.Invocation (doubleBase base) := by
  let sc := doubleScope base s
  let small := view sc s
  have scEq := double_scope_eq base s
  have src := h.viewSrc
  have dst := h.viewDst
  have stk := h.viewStack
  have memStack := child_stack_inside inv.stackValid (by decide : 384 ≤ 544)
  have memResult := local_inside inv.stackValid Local.accumulator
  have regStack : ∀ p, (childStack inv.cpu 384).Contains p → sc.exclusive p := by
    intro p hp
    change (Secp256k1PointDouble.ARM64.scopeAt (doubleBase base) small).exclusive p
    exact Or.inl (stk.symm ▸ hp)
  have regResult : ∀ p, (accumulator inv.cpu).Contains p → sc.exclusive p := by
    intro p hp
    change (Secp256k1PointDouble.ARM64.scopeAt (doubleBase base) small).exclusive p
    exact Or.inr (dst.symm ▸ hp)
  have readFinite (r : Region) (held : ∀ p, r.Contains p → sc.protected p)
      (read : Readable r s.mem) : Readable r small.mem :=
    fun p hp => restrict_byte_read (held p hp) (read p hp)
  have writeFinite (r : Region) (held : ∀ p, r.Contains p → sc.exclusive p)
      (write : Writable r s.mem) : Writable r small.mem :=
    fun p hp => restrict_byte_write (held p hp) (write p hp)
  have mod := double_modulus base
  have b3Eq := double_b3 base
  have srcReduced : Reduced small.mem (Secp256k1PointDouble.ARM64.source small).base := by
    rw [src]
    change Reduced (view sc s).mem (accumulator inv.cpu).base
    exact ⟨by simpa only [value_view] using h.reduced.x, by simpa only [value_view] using h.reduced.y, by simpa only [value_view] using h.reduced.z⟩
  refine {
    cpu := small
    pc := h.pc
    live := h.active.live
    loaded := ?_
    codeValid := fun i => inv.codeValid (.double i)
    stackValid := stk.symm ▸ child_stack_valid inv.stackValid (by decide)
    inputValid := src.symm ▸ local_valid inv.stackValid .accumulator
    outputValid := dst.symm ▸ local_valid inv.stackValid .accumulator
    modulusValid := mod.symm ▸ field_modulus_valid inv
    b3Valid := b3Eq.symm ▸ inv.b3Valid
    aligned := h.active.aligned
    returnAligned := ?_
    inputAligned := src.symm ▸ local_aligned inv .accumulator
    outputAligned := dst.symm ▸ local_aligned inv .accumulator
    modulusAligned := mod.symm ▸ field_modulus_aligned inv
    b3Aligned := b3Eq.symm ▸ inv.b3Aligned
    returnOutside := ?_
    compatible := Or.inl (congrArg Region.base (dst.trans src.symm))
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
    xReduced := srcReduced.x
    yReduced := srcReduced.y
    zReduced := srcReduced.z
    point := ?_
    permissions := scEq.symm ▸ view_scoped sc s.mem
  }
  · intro i
    have loaded : (Secp256k1PointDouble.ARM64.images (doubleBase base) i).CodeLoaded s.mem :=
      h.active.loaded (.double i)
    apply code_view loaded
    rw [Secp256k1PointDouble.ARM64.image_bytes, Secp256k1PointDouble.ARM64.image_base]
    intro off fits
    exact Or.inl (Or.inl ⟨i, caller_region_contains_offset _ (inv.codeValid (.double i)) _ fits⟩)
  · rw [view_reg, h.lr]
    exact aligned_delta (baseAligned h) (by decide)
  · intro i
    rw [view_reg, h.lr]
    exact double_return_outside base i
  · rw [stk, src]
    exact child_stack_disjoint inv.stackValid (by decide) .accumulator
  · rw [stk, dst]
    exact child_stack_disjoint inv.stackValid (by decide) .accumulator
  · intro i
    rw [stk]
    exact disjoint_subsets (inv.stackCode (.double i)) memStack (fun _ h => h)
  · rw [stk, mod]
    exact disjoint_subsets inv.stackModulus memStack (field_modulus_inside inv)
  · rw [stk, b3Eq]
    exact disjoint_subsets inv.stackB3 memStack (fun _ h => h)
  · intro i
    rw [dst]
    exact disjoint_subsets (inv.stackCode (.double i)) memResult (fun _ h => h)
  · rw [dst, mod]
    exact disjoint_subsets inv.stackModulus memResult (field_modulus_inside inv)
  · rw [dst, b3Eq]
    exact disjoint_subsets inv.stackB3 memResult (fun _ h => h)
  · rw [src]
    exact readFinite _ (fun p hp => Or.inr (regResult p hp)) (fun p hp =>
      h.active.read inv.stackRead p (memResult p hp))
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
  · rw [src]
    change Valid (pointAt (view sc s).mem (accumulator inv.cpu).base)
    simpa only [point_view] using h.point

structure DoubleEffect {base : Word} {inv : Invocation base} {s : Arm64.State}
    (ready : DoubleReady inv s) (events : List InstructionObservation) (out : Arm64.State) : Prop where
  run : LinkedExecution (images base) s events out
  active : Active inv out
  pc : out.pc = base + 0xac#64
  registers : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  platform : out.readReg64 .x18 = s.readReg64 .x18
  output : Doubles (pointAt s.mem (accumulator inv.cpu).base)
    (pointAt out.mem (accumulator inv.cpu).base)
  reduced : Reduced out.mem (accumulator inv.cpu).base
  frame : ∀ p, ¬ (childStack inv.cpu 384).Contains p → ¬ (accumulator inv.cpu).Contains p →
    out.mem.cells p = s.mem.cells p
  observed : ∃ small, Secp256k1PointDouble.ARM64.SerialEffect (doubleInvocation ready) events small

theorem double_call {base : Word} {inv : Invocation base} {s : Arm64.State} (ready : DoubleReady inv s) :
    ∃ events out, DoubleEffect ready events out := by
  let child := doubleInvocation ready
  let sc := doubleScope base s
  obtain ⟨events, small, proof⟩ := Secp256k1PointDouble.ARM64.execute_serial child
  obtain ⟨out, restored, eq, frame⟩ := restore_linked_path proof.run s (by rfl)
  have branch := embed_double restored
  have fullFrame (p : Word) (stackAway : ¬ (childStack inv.cpu 384).Contains p)
      (outputAway : ¬ (accumulator inv.cpu).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply frame p
    intro hit
    change (Secp256k1PointDouble.ARM64.stack s).Contains p ∨
      (Secp256k1PointDouble.ARM64.destination s).Contains p at hit
    rw [double_stack_shape ready.active] at hit
    rcases hit with hs | ho
    · exact stackAway hs
    · apply outputAway
      simpa only [Secp256k1PointDouble.ARM64.destination, ready.dst] using ho
  have keepMemory (p : Word) (away : ¬ (stack inv.cpu).Contains p) :
      out.mem.cells p = s.mem.cells p :=
    fullFrame p (fun hit => away (child_stack_inside inv.stackValid (by decide) p hit))
      (fun hit => away (local_inside inv.stackValid .accumulator p hit))
  have live : out.status = .Running := by
    have h := proof.returned.live
    rwa [eq, view_live] at h
  have sp : out.sp = s.sp := by
    have h := proof.returned.sp
    rw [eq, view_sp] at h
    exact h
  have pc : out.pc = base + 0xac#64 := by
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
  have outAddr : (Secp256k1PointDouble.ARM64.destination child.cpu).base = (accumulator inv.cpu).base :=
    congrArg Region.base ready.viewDst
  have inAddr : (Secp256k1PointDouble.ARM64.source child.cpu).base = (accumulator inv.cpu).base :=
    congrArg Region.base ready.viewSrc
  have reduced : Reduced small.mem (accumulator inv.cpu).base := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [← outAddr] using proof.output.reducedX
    · simpa only [← outAddr] using proof.output.reducedY
    · simpa only [← outAddr] using proof.output.reducedZ
  rw [eq] at reduced
  have output := proof.output.doubles
  change Doubles (pointAt (view sc s).mem (Secp256k1PointDouble.ARM64.source child.cpu).base)
    (pointAt small.mem (Secp256k1PointDouble.ARM64.destination child.cpu).base) at output
  rw [inAddr, outAddr, eq, point_view, point_view] at output
  refine ⟨events, out, ⟨branch, ready.active.advance branch live sp keepMemory, pc, reg, platform, output,
    ⟨?_, ?_, ?_⟩, fullFrame, ⟨small, proof⟩⟩⟩
  · simpa only [value_view] using reduced.x
  · simpa only [value_view] using reduced.y
  · simpa only [value_view] using reduced.z

end Discv5.Imported.Secp256k1PointMul.ARM64
