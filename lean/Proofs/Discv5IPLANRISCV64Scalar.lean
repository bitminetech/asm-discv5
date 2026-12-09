import Models.Discv5IPLANRISCV64Scalar
import Proofs.Discv5IPLANRISCV64
import Proofs.Discv5IPLANRISCV64RAM
import Proofs.RISCV64LinkedFetch

namespace Discv5.IPLAN.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

theorem Kept.refl (s : Machine) : Kept s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {a b c : Machine} (before : Kept a b) (after : Kept b c) : Kept a c :=
  ⟨fun r h => (after.registers r h).trans (before.registers r h), after.tags.trans before.tags,
    after.output.trans before.output, after.counter.trans before.counter, after.choice.trans before.choice⟩

theorem put_keeps (s : Machine) (r : Register) (v : RegisterType r) (scratch : writable r = true) :
    Kept s (put s r v) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro q h
  apply read_put_other
  intro equal
  subst q
  rw [scratch] at h
  contradiction

theorem Stable.refl (place : Placement) (base p : Address) (s : Machine) :
    Stable place base p s s := ⟨Kept.refl _, RAMFrame.refl _ _, fun _ _ => rfl⟩

theorem Stable.trans {place : Placement} {base p : Address} {s t u : Machine}
    (left : Stable place base p s t) (right : Stable place base p t u) :
    Stable place base p s u :=
  ⟨left.1.trans right.1, left.2.1.trans right.2.1, fun v hv => (right.2.2 v hv).trans (left.2.2 v hv)⟩

theorem stable_same {place : Placement} {base p : Address} {s t : Machine}
    (kept : Kept s t) (memory : t.mem = s.mem) : Stable place base p s t :=
  ⟨kept, RAMFrame.same memory, fun _ _ => congrArg (fun m => m[_]?) memory⟩

theorem putPC_agrees {s : Machine} {regs : Registers} (same : agrees s regs) (v : Address) :
    agrees (put s .PC v) regs := by
  intro i
  cases i
  · exact same .zero
  case ra => exact (read_put_other s .PC .x1 v (by decide)).trans (same .ra)
  case t0 => exact (read_put_other s .PC .x5 v (by decide)).trans (same .t0)
  case a0 => exact (read_put_other s .PC .x10 v (by decide)).trans (same .a0)
  case a1 => exact (read_put_other s .PC .x11 v (by decide)).trans (same .a1)
  case a2 => exact (read_put_other s .PC .x12 v (by decide)).trans (same .a2)
  case a3 => exact (read_put_other s .PC .x13 v (by decide)).trans (same .a3)
  case a4 => exact (read_put_other s .PC .x14 v (by decide)).trans (same .a4)
  case a5 => exact (read_put_other s .PC .x15 v (by decide)).trans (same .a5)
  case a6 => exact (read_put_other s .PC .x16 v (by decide)).trans (same .a6)

theorem putNext_agrees {s : Machine} {regs : Registers} (same : agrees s regs) (v : Address) :
    agrees (put s .nextPC v) regs := by
  intro i
  cases i
  · exact same .zero
  case ra => exact (read_put_other s .nextPC .x1 v (by decide)).trans (same .ra)
  case t0 => exact (read_put_other s .nextPC .x5 v (by decide)).trans (same .t0)
  case a0 => exact (read_put_other s .nextPC .x10 v (by decide)).trans (same .a0)
  case a1 => exact (read_put_other s .nextPC .x11 v (by decide)).trans (same .a1)
  case a2 => exact (read_put_other s .nextPC .x12 v (by decide)).trans (same .a2)
  case a3 => exact (read_put_other s .nextPC .x13 v (by decide)).trans (same .a3)
  case a4 => exact (read_put_other s .nextPC .x14 v (by decide)).trans (same .a4)
  case a5 => exact (read_put_other s .nextPC .x15 v (by decide)).trans (same .a5)
  case a6 => exact (read_put_other s .nextPC .x16 v (by decide)).trans (same .a6)

theorem GPR.run_read (s : Machine) (r : GPR) (v : Address) (h : r.read s = some v) :
    (rX_bits (.Regidx r.number)).run s = .ok v s := by
  cases r
  · have same : (0#64) = v := Option.some.inj h
    subst v
    rfl
  case ra =>
    have value : s.regs.get? .x1 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x1 v value]
  case t0 =>
    have value : s.regs.get? .x5 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x5 v value]
  case a0 =>
    have value : s.regs.get? .x10 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x10 v value]
  case a1 =>
    have value : s.regs.get? .x11 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x11 v value]
  case a2 =>
    have value : s.regs.get? .x12 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x12 v value]
  case a3 =>
    have value : s.regs.get? .x13 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x13 v value]
  case a4 =>
    have value : s.regs.get? .x14 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x14 v value]
  case a5 =>
    have value : s.regs.get? .x15 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x15 v value]
  case a6 =>
    have value : s.regs.get? .x16 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x16 v value]

theorem GPR.run_write (s : Machine) (r : GPR) (v : Address) :
    (wX_bits (.Regidx r.number) v).run s = .ok () (r.write s v) := by
  cases r <;> rfl

theorem GPR.mem_write (s : Machine) (r : GPR) (v : Address) :
    (r.write s v).mem = s.mem := by cases r <;> rfl

theorem GPR.next_write (s : Machine) (r : GPR) (v : Address) :
    (r.write s v).regs.get? .nextPC = s.regs.get? .nextPC := by
  cases r
  · rfl
  all_goals apply read_put_other <;> decide

theorem GPR.write_keeps (s : Machine) (r : GPR) (v : Address) (permit : r ≠ .ra) :
    Kept s (r.write s v) := by
  cases r
  · exact Kept.refl _
  · exact (permit rfl).elim
  all_goals apply put_keeps <;> decide

theorem agrees_write {s : Machine} {rf : Registers} (live : agrees s rf) (r : GPR) (v : Address) :
    agrees (r.write s v) (setReg rf r v) := by
  intro i
  have old := live i
  by_cases same : i = r
  · subst i
    cases r
    · exact live .zero
    · exact read_put s .x1 v
    · exact read_put s .x5 v
    · exact read_put s .x10 v
    · exact read_put s .x11 v
    · exact read_put s .x12 v
    · exact read_put s .x13 v
    · exact read_put s .x14 v
    · exact read_put s .x15 v
    · exact read_put s .x16 v
  · have result : setReg rf r v i = rf i := by simp [setReg, same]
    rw [result]
    cases r <;> cases i
    all_goals
      first
      | exact (same rfl).elim
      | exact old
      | simp only [GPR.read, GPR.write] at old ⊢
        rw [read_put_other _ _ _ _ (by decide)]
        exact old

theorem site_listed (i : Slot) : siteAt i ∈ sites := List.getElem_mem (by exact i.isLt)

private theorem normalize_site {i : Site} (member : i ∈ sites) :
    executeLeaf i.instr = executeScalar ((lowerToLocal i.scalar).getD .returnToLink).lower := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem execute_scalar_of_site (i : Slot) :
    executeLeaf (siteAt i).instr = executeScalar (localAt i).lower :=
  normalize_site (site_listed i)

private theorem local_word {i : Site} (member : i ∈ sites) :
    ((lowerToLocal i.scalar).getD .returnToLink).lower = i.scalar := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem local_pinned (i : Slot) : (localAt i).lower = (siteAt i).scalar :=
  local_word (site_listed i)

theorem retire_site {s updated : Machine} (i : Slot)
    (current target : Address) (atPC : s.regs.get? .PC = some current)
    (effect : (executeScalar (localAt i).lower).run
      (put s .nextPC (current + BitVec.ofNat 64 (siteAt i).encoding.width)) =
        .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some target) :
    (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true (put updated .PC target) := by
  have readPC : (get_arch_pc ()).run s = .ok current s := run_read s .PC current atPC
  simp only [retireDecoded, run_bind, readPC, run_next_pc, execute_scalar_of_site i,
    effect, run_tick _ _ atNext, run_pure]

theorem run_add (s : Machine) (rf : Registers)
    (dst src : GPR) (known : src.read s = some (rf src)) (imm : BitVec 12) :
    (executeScalar (Local.add dst src imm).lower).run s =
      .ok (.Retire_Success ()) (dst.write s (rf src + imm.signExtend 64)) := by
  simp only [Local.lower, executeScalar, execute_ITYPE, run_bind, run_pure,
    src.run_read s _ known]
  exact (GPR.run_write s dst _ ▸ rfl)

theorem run_mask (s : Machine) (rf : Registers)
    (dst src : GPR) (known : src.read s = some (rf src)) (imm : BitVec 12) :
    (executeScalar (Local.mask dst src imm).lower).run s =
      .ok (.Retire_Success ()) (dst.write s (rf src &&& imm.signExtend 64)) := by
  simp only [Local.lower, executeScalar, execute_ITYPE, run_bind, run_pure,
    src.run_read s _ known]
  rw [show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, dst.run_write s _]
  rfl

theorem run_upper (s : Machine) (dst : GPR) (imm : BitVec 20) :
    (executeScalar (Local.upper dst imm).lower).run s =
      .ok (.Retire_Success ()) (dst.write s ((imm ++ 0#12).signExtend 64)) := by
  simp only [Local.lower, executeScalar, execute_UTYPE, run_bind, run_pure]
  rw [show sign_extend (m := 64) (imm +++ 0#12) = (imm ++ 0#12).signExtend 64 from rfl, dst.run_write s _]
  rfl

theorem run_shl (s : Machine) (rf : Registers)
    (dst src : GPR) (known : src.read s = some (rf src)) (amt : BitVec 6) :
    (executeScalar (Local.shl dst src amt).lower).run s =
      .ok (.Retire_Success ()) (dst.write s (rf src <<< amt.toNat)) := by
  simp only [Local.lower, executeScalar, execute_SHIFTIOP, run_bind, run_pure,
    src.run_read s _ known]
  have bits : Sail.BitVec.extractLsb amt ((↑Functions.log2_xlen : Int) -i 1) 0 = amt := by
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.extractLsb, Functions.log2_xlen, amt.isLt]
  rw [bits]
  exact (dst.run_write s (rf src <<< amt.toNat) ▸ rfl)

theorem run_shr (s : Machine) (rf : Registers)
    (dst src : GPR) (known : src.read s = some (rf src)) (amt : BitVec 6) :
    (executeScalar (Local.shr dst src amt).lower).run s =
      .ok (.Retire_Success ()) (dst.write s (rf src >>> amt.toNat)) := by
  simp only [Local.lower, executeScalar, execute_SHIFTIOP, run_bind, run_pure,
    src.run_read s _ known]
  have bits : Sail.BitVec.extractLsb amt ((↑Functions.log2_xlen : Int) -i 1) 0 = amt := by
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.extractLsb, Functions.log2_xlen, amt.isLt]
  rw [bits]
  exact (dst.run_write s (rf src >>> amt.toNat) ▸ rfl)

theorem run_branch (s : Machine) (rf : Registers)
    (lhs rhs : GPR) (left : lhs.read s = some (rf lhs)) (right : rhs.read s = some (rf rhs)) (sense : Bool) (imm : BitVec 13) (current : Address)
    (atPC : s.regs.get? .PC = some current)
    (aligned : ((rf lhs == rf rhs) == sense) = true →
      Sail.BitVec.access (current + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (executeScalar (Local.branch lhs rhs sense imm).lower).run s =
      .ok (.Retire_Success ())
        (if (rf lhs == rf rhs) == sense then put s .nextPC (current + imm.signExtend 64) else s) := by
  have off : sign_extend (m := 64) imm = imm.signExtend 64 := rfl
  have jump (take : ((rf lhs == rf rhs) == sense) = true) :=
    permit_jump s (current + imm.signExtend 64) (aligned take) compressed
  by_cases equal : rf lhs = rf rhs
  · cases sense
    · simp [Local.lower, executeScalar, execute_BTYPE, run_bind, run_pure, equal, RETIRE_SUCCESS,
        lhs.run_read s _ left, rhs.run_read s _ right]
    · have yes := jump (by simp [equal])
      simp [Local.lower, executeScalar, execute_BTYPE, run_bind, run_pure, off, equal,
        lhs.run_read s _ left, rhs.run_read s _ right, run_read s .PC current atPC, yes]
  · cases sense
    · have yes := jump (by simp [equal])
      simp [Local.lower, executeScalar, execute_BTYPE, run_bind, run_pure, off, equal,
        lhs.run_read s _ left, rhs.run_read s _ right, run_read s .PC current atPC, yes]
    · simp [Local.lower, executeScalar, execute_BTYPE, run_bind, run_pure, equal, RETIRE_SUCCESS,
        lhs.run_read s _ left, rhs.run_read s _ right]

theorem run_jump (s : Machine) (imm : BitVec 21) (current next : Address)
    (atPC : s.regs.get? .PC = some current) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (current + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (executeScalar (Local.jump imm).lower).run s =
      .ok (.Retire_Success ()) (put s .nextPC (current + imm.signExtend 64)) := by
  have off : sign_extend (m := 64) imm = imm.signExtend 64 := rfl
  simp only [Local.lower, executeScalar, execute_JAL, get_next_pc, run_bind,
    run_read s .nextPC next atNext, run_read s .PC current atPC, off,
    permit_jump s _ aligned compressed]
  rfl

private theorem read_mapped {place : Placement} {initial s : Machine} {base p : Address}
    (platform : LinuxBoundary place base p initial) (stable : Stable place base p initial s)
    (src : GPR) (origin : Address) (known : src.read s = some origin) (off : Address) (width : Nat)
    (validWidth : width = 1 ∨ width = 8) (loan : Span (input p) (origin + off) width)
    (alignment : width = 8 → (origin + off).toNat % 8 = 0) :
    (vmem_read (.Regidx src.number) off width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes place.mapping (origin + off) width)) s := by
  have first : (input p).Contains (origin + off) := by
    have widthPositive : 0 < width := by omega
    simpa only [BitVec.add_zero] using loan 0 widthPositive
  have source : (get_transformed_data_addr (.Regidx src.number) off (.Load .Data) width).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (origin + off))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, src.run_read s _ known,
      run_map, platform.unmasked s stable _ first]
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := platform.dataProfile s stable
  have user : s.regs.get? .cur_privilege = some .User :=
    (stable.1.registers .cur_privilege rfl).trans platform.user
  have ram := (platform.dataRAM s stable _ width validWidth alignment loan).ordinary
  have nativeRead : (vmem_read_addr (.Virtaddr (origin + off)) width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes place.mapping (origin + off) width)) s := by
    rcases validWidth with rfl | rfl
    · exact byte_vmem_from_RAM status mode atStatus mprv user translation ram
    · exact word_vmem_from_RAM status mode atStatus mprv user translation ram (alignment rfl)
  simp only [EStateM.run] at source nativeRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, nativeRead]

theorem run_byte {place : Placement} {initial s : Machine} {base p : Address}
    (platform : LinuxBoundary place base p initial) (stable : Stable place base p initial s)
    (rf : Registers) (dst src : GPR) (known : src.read s = some (rf src)) (imm : BitVec 12)
    (loan : Span (input p) (rf src + imm.signExtend 64) 1) :
    (executeScalar (Local.byte dst src imm).lower).run s =
      .ok (.Retire_Success ()) (dst.write s ((place.mapping.byteAt (rf src + imm.signExtend 64)).zeroExtend 64)) := by
  have water := read_mapped platform stable src (rf src) known (imm.signExtend 64) 1 (.inl rfl) loan
    (by intro fact; omega)
  have limit : (LeanRV64D.assert ((1 : Nat) ≤b Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29").run s = .ok () s := rfl
  simp only [Local.lower, executeScalar, execute_LOAD, run_bind, limit,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, show Int.toNat (1 : Int) = 1 from rfl]
  rw [show (vmem_read (.Regidx src.number) (imm.signExtend 64) (Int.toNat (1 : Int))
    (.Load .Data) false false false).run s = _ from water]
  dsimp only [run_bind]
  have data : extend_value true (mappedBytes place.mapping (rf src + imm.signExtend 64) 1) =
      (place.mapping.byteAt (rf src + imm.signExtend 64)).zeroExtend 64 := rfl
  have committed : (wX_bits (.Regidx dst.number)
      (extend_value true (mappedBytes place.mapping (rf src + imm.signExtend 64) 1))).run s =
      .ok () (dst.write s ((place.mapping.byteAt (rf src + imm.signExtend 64)).zeroExtend 64)) :=
    dst.run_write s _
  have effect : ((wX_bits (.Regidx dst.number)
      (extend_value true (mappedBytes place.mapping (rf src + imm.signExtend 64) 1)) >>= fun _ =>
        pure RETIRE_SUCCESS) : SailM ExecutionResult).run s =
      .ok (.Retire_Success ()) (dst.write s ((place.mapping.byteAt (rf src + imm.signExtend 64)).zeroExtend 64)) := by
    simp only [run_bind, committed, run_pure, RETIRE_SUCCESS]
  exact effect

theorem run_word {place : Placement} {initial s : Machine} {base p : Address}
    (platform : LinuxBoundary place base p initial) (stable : Stable place base p initial s)
    (rf : Registers) (dst src : GPR) (known : src.read s = some (rf src)) (imm : BitVec 12)
    (loan : Span (input p) (rf src + imm.signExtend 64) 8)
    (aligned : (rf src + imm.signExtend 64).toNat % 8 = 0) :
    (executeScalar (Local.word dst src imm).lower).run s =
      .ok (.Retire_Success ()) (dst.write s (mappedBytes place.mapping (rf src + imm.signExtend 64) 8)) := by
  have ram := read_mapped platform stable src (rf src) known (imm.signExtend 64) 8 (.inr rfl) loan
    (fun _ => aligned)
  have limit : (LeanRV64D.assert ((8 : Nat) ≤b Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29").run s = .ok () s := rfl
  simp only [Local.lower, executeScalar, execute_LOAD, run_bind, limit,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, show Int.toNat (8 : Int) = 8 from rfl]
  rw [show (vmem_read (.Regidx src.number) (imm.signExtend 64) (Int.toNat (8 : Int))
    (.Load .Data) false false false).run s = _ from ram]
  dsimp only [run_bind]
  have data (value : BitVec 64) : extend_value false value = value := by
    change value.signExtend 64 = value
    simp
  let value : BitVec 64 := mappedBytes place.mapping (rf src + imm.signExtend 64) 8
  have committed : (wX_bits (.Regidx dst.number) (extend_value false value)).run s =
      .ok () (dst.write s value) := by rw [data]; exact dst.run_write s _
  have effect : ((wX_bits (.Regidx dst.number) (extend_value false value) >>= fun _ =>
      pure RETIRE_SUCCESS) : SailM ExecutionResult).run s =
      .ok (.Retire_Success ()) (dst.write s value) := by
    simp only [run_bind, committed, run_pure, RETIRE_SUCCESS]
  simpa only [value] using effect

def Local.allowedDest : Local → Prop
  | .add dst .. | .mask dst .. | .shl dst .. | .shr dst .. | .upper dst .. |
    .byte dst .. | .word dst .. => dst ≠ .ra
  | _ => True

private instance (op : Local) : Decidable op.allowedDest := by
  cases op <;> unfold Local.allowedDest <;> infer_instance

theorem slot_destination (i : Slot) : (localAt i).allowedDest :=
  (by decide +kernel : ∀ slot : Slot, (localAt slot).allowedDest) i

def ReadGranted (p : Address) (access : Option (Address × Nat)) : Prop :=
  ∀ a w, access = some (a, w) → Span (input p) a w ∧ (w = 8 → a.toNat % 8 = 0)

structure ScalarResult (s after : Machine) (rf : Registers) (target : Address) : Prop where
  known : agrees after rf
  next : after.regs.get? .nextPC = some target
  memory : after.mem = s.mem
  kept : Kept s after

private theorem storeRegister (s : Machine) (rf : Registers) (known : agrees s rf)
    (dst : GPR) (v next : Address) (scratch : dst ≠ .ra) (atNext : s.regs.get? .nextPC = some next) :
    ScalarResult s (dst.write s v) (setReg rf dst v) next :=
  ⟨agrees_write known dst v, (dst.next_write s v).trans atNext, dst.mem_write s v,
    dst.write_keeps s v scratch⟩

private theorem updateNext (s : Machine) (rf : Registers) (known : agrees s rf) (next : Address) :
    ScalarResult s (put s .nextPC next) rf next :=
  ⟨putNext_agrees known next, read_put s .nextPC next, rfl, put_keeps s .nextPC next rfl⟩

theorem native_scalar {place : Placement} {base p : Address} {initial s : Machine}
    (boundary : LinuxBoundary place base p initial) (live : Stable place base p initial s)
    (op : Local) (scratch : op.allowedDest) (rf : Registers) (known : agrees s rf) (cur next : Address)
    (atPC : s.regs.get? .PC = some cur) (atNext : s.regs.get? .nextPC = some next)
    (loan : ReadGranted p (op.read rf))
    (aligned : Sail.BitVec.access (op.target rf cur next) 0 = 0#1) :
    ∃ after, (executeScalar op.lower).run s = .ok (.Retire_Success ()) after ∧
      ScalarResult s after (op.update rf place.mapping) (op.target rf cur next) := by
  cases op with
  | add dst src imm =>
    exact ⟨_, run_add s rf dst src (known src) imm, storeRegister s rf known dst _ next scratch atNext⟩
  | mask dst src imm =>
    exact ⟨_, run_mask s rf dst src (known src) imm, storeRegister s rf known dst _ next scratch atNext⟩
  | shl dst src amount =>
    exact ⟨_, run_shl s rf dst src (known src) amount, storeRegister s rf known dst _ next scratch atNext⟩
  | shr dst src amount =>
    exact ⟨_, run_shr s rf dst src (known src) amount, storeRegister s rf known dst _ next scratch atNext⟩
  | upper dst imm =>
    exact ⟨_, run_upper s dst imm, storeRegister s rf known dst _ next scratch atNext⟩
  | byte dst src imm =>
    have grant := loan _ _ rfl
    exact ⟨_, run_byte boundary live rf dst src (known src) imm grant.1,
      storeRegister s rf known dst _ next scratch atNext⟩
  | word dst src imm =>
    have grant := loan _ _ rfl
    exact ⟨_, run_word boundary live rf dst src (known src) imm grant.1 (grant.2 rfl),
      storeRegister s rf known dst _ next scratch atNext⟩
  | branch lhs rhs sense off =>
    change Sail.BitVec.access
      (if (rf lhs == rf rhs) == sense then cur + off.signExtend 64 else next) 0 = 0#1 at aligned
    have alignedTaken (taken : ((rf lhs == rf rhs) == sense) = true) :
        Sail.BitVec.access (cur + off.signExtend 64) 0 = 0#1 := by
      rwa [if_pos taken] at aligned
    have executed := run_branch s rf lhs rhs (known lhs) (known rhs) sense off cur atPC alignedTaken (boundary.profile s live).1
    let taken := ((rf lhs == rf rhs) == sense) = true
    let jumpTo := cur + off.signExtend 64
    refine ⟨if taken then put s .nextPC jumpTo else s, executed, ?_⟩
    change ScalarResult s (if taken then put s .nextPC jumpTo else s) rf (if taken then jumpTo else next)
    by_cases condition : taken
    · rw [if_pos condition, if_pos condition]
      exact updateNext s rf known _
    · rw [if_neg condition, if_neg condition]
      exact ⟨known, atNext, rfl, Kept.refl _⟩
  | jump off =>
    exact ⟨_, run_jump s off cur next atPC atNext aligned (boundary.profile s live).1, updateNext s rf known _⟩
  | returnToLink =>
    exact ⟨_, run_link_return s (rf .ra) next (known .ra) atNext aligned
      (boundary.profile s live).1 (boundary.profile s live).2, updateNext s rf known _⟩

end Discv5.IPLAN.RISCV64
