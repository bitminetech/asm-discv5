import Models.Discv5ShellEndpointLinuxRISCV64Scalar
import Proofs.Discv5ShellEndpointLinuxRISCV64
import Proofs.Discv5ENREndpointRISCV64RAM
import Proofs.Discv5RequestMessageRISCV64HalfRead
import Proofs.RISCV64LinkedFetch

namespace Discv5.ShellEndpoint.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)

open Discv5.ENREndpoint.RISCV64

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

theorem Kept.refl (s : Machine) : Kept s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {a b c : Machine} (before : Kept a b) (after : Kept b c) : Kept a c :=
  ⟨fun r h => (after.registers r h).trans (before.registers r h), after.tags.trans before.tags,
    after.output.trans before.output, after.counter.trans before.counter, after.choice.trans before.choice⟩

theorem put_keeps (s : Machine) (r : Register) (v : RegisterType r) (scratch : volatile r = true) :
    Kept s (put s r v) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro q h
  apply read_put_other
  intro equal
  subst q
  rw [scratch] at h
  contradiction

theorem Stable.refl (place : Placement) (base p : Address) (s : Machine) :
    Stable place base p s s := ⟨Kept.refl _, MetadataFrame.refl _ _, fun _ _ => rfl⟩

theorem Stable.trans {place : Placement} {base p : Address} {s t u : Machine}
    (left : Stable place base p s t) (right : Stable place base p t u) :
    Stable place base p s u :=
  ⟨left.1.trans right.1, left.2.1.trans right.2.1, fun v hv => (right.2.2 v hv).trans (left.2.2 v hv)⟩

theorem stable_same {place : Placement} {base p : Address} {s t : Machine}
    (kept : Kept s t) (memory : t.mem = s.mem) : Stable place base p s t :=
  ⟨kept, MetadataFrame.same memory, fun _ _ => congrArg (fun m => m[_]?) memory⟩

theorem putPC_agrees {s : Machine} {rf : Registers} (same : agrees s rf) (v : Address) :
    agrees (put s .PC v) rf := by
  intro r
  have known := same r
  cases r
  · exact known
  all_goals
    simp only [GPR.read] at known ⊢
    rw [read_put_other _ _ _ _ (by decide)]
    exact known

theorem putNext_agrees {s : Machine} {rf : Registers} (same : agrees s rf) (v : Address) :
    agrees (put s .nextPC v) rf := by
  intro r
  have known := same r
  cases r
  · exact known
  all_goals
    simp only [GPR.read] at known ⊢
    rw [read_put_other _ _ _ _ (by decide)]
    exact known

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
  case t1 =>
    have value : s.regs.get? .x6 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x6 v value]
  case t2 =>
    have value : s.regs.get? .x7 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x7 v value]
  case t3 =>
    have value : s.regs.get? .x28 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x28 v value]
  case t4 =>
    have value : s.regs.get? .x29 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x29 v value]
  case a0 =>
    have value : s.regs.get? .x10 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x10 v value]
  case a1 =>
    have value : s.regs.get? .x11 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x11 v value]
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

theorem GPR.write_keeps (s : Machine) (r : GPR) (v : Address) (permit : r ≠ .ra ∧ r ≠ .a1) :
    Kept s (r.write s v) := by
  cases r
  · exact Kept.refl _
  · exact (permit.1 rfl).elim
  case a1 => exact (permit.2 rfl).elim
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
    · exact read_put s .x6 v
    · exact read_put s .x7 v
    · exact read_put s .x28 v
    · exact read_put s .x29 v
    · exact read_put s .x10 v
    · exact read_put s .x11 v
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
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem execute_scalar_of_site (i : Slot) :
    executeLeaf (siteAt i).instr = executeScalar (localAt i).lower :=
  normalize_site (site_listed i)

private theorem local_word {i : Site} (member : i ∈ sites) :
    ((lowerToLocal i.scalar).getD .returnToLink).lower = i.scalar := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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

theorem run_add (s : Machine) (rf : Registers) (known : agrees s rf)
    (dst src : GPR) (imm : BitVec 12) :
    (executeScalar (Local.add dst src imm).lower).run s =
      .ok (.Retire_Success ()) (dst.write s (rf src + imm.signExtend 64)) := by
  simp only [Local.lower, executeScalar, execute_ITYPE, run_bind, run_pure,
    src.run_read s _ (known src)]
  exact (GPR.run_write s dst _ ▸ rfl)

theorem run_mask (s : Machine) (rf : Registers) (known : agrees s rf)
    (dst src : GPR) (imm : BitVec 12) :
    (executeScalar (Local.mask dst src imm).lower).run s =
      .ok (.Retire_Success ()) (dst.write s (rf src &&& imm.signExtend 64)) := by
  simp only [Local.lower, executeScalar, execute_ITYPE, run_bind, run_pure,
    src.run_read s _ (known src)]
  rw [show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, dst.run_write s _]
  rfl

theorem run_bitOr (s : Machine) (rf : Registers) (known : agrees s rf) (dst lhs rhs : GPR) :
    (executeScalar (Local.bitOr dst lhs rhs).lower).run s =
      .ok (.Retire_Success ()) (dst.write s (rf lhs ||| rf rhs)) := by
  simp only [Local.lower, executeScalar, execute_RTYPE, run_bind, run_pure,
    lhs.run_read s _ (known lhs), rhs.run_read s _ (known rhs), dst.run_write s _]
  rfl

theorem run_upper (s : Machine) (dst : GPR) (imm : BitVec 20) :
    (executeScalar (Local.upper dst imm).lower).run s =
      .ok (.Retire_Success ()) (dst.write s ((imm ++ 0#12).signExtend 64)) := by
  simp only [Local.lower, executeScalar, execute_UTYPE, run_bind, run_pure,
    show sign_extend (m := 64) (imm ++ 0#12) = (imm ++ 0#12).signExtend 64 from rfl,
    dst.run_write s _]
  rfl

theorem run_shift (s : Machine) (rf : Registers) (known : agrees s rf)
    (dst src : GPR) (amount : BitVec 6) (left : Bool) :
    (executeScalar (Local.shift dst src amount left).lower).run s =
      .ok (.Retire_Success ())
        (dst.write s (if left then rf src <<< amount.toNat else rf src >>> amount.toNat)) := by
  cases left <;> simp only [Local.lower, executeScalar, execute_SHIFTIOP, run_bind, run_pure,
    Bool.false_eq_true, ↓reduceIte, src.run_read s _ (known src)]
  all_goals
    simp only [Sail.shift_bits_left, Sail.shift_bits_right, Sail.BitVec.extractLsb, Functions.log2_xlen]
    have selection : BitVec.extractLsb ((↑(6 : Nat) - (1 : Int)).toNat) 0 amount = amount := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt amount.isLt]
    simp only [selection, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq',
      dst.run_write s _, RETIRE_SUCCESS]
    rfl

theorem run_branch (s : Machine) (rf : Registers) (known : agrees s rf)
    (lhs rhs : GPR) (sense : Bool) (imm : BitVec 13) (current : Address)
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
        lhs.run_read s _ (known lhs), rhs.run_read s _ (known rhs)]
    · have yes := jump (by simp [equal])
      simp [Local.lower, executeScalar, execute_BTYPE, run_bind, run_pure, off, equal,
        lhs.run_read s _ (known lhs), rhs.run_read s _ (known rhs), run_read s .PC current atPC, yes]
  · cases sense
    · have yes := jump (by simp [equal])
      simp [Local.lower, executeScalar, execute_BTYPE, run_bind, run_pure, off, equal,
        lhs.run_read s _ (known lhs), rhs.run_read s _ (known rhs), run_read s .PC current atPC, yes]
    · simp [Local.lower, executeScalar, execute_BTYPE, run_bind, run_pure, equal, RETIRE_SUCCESS,
        lhs.run_read s _ (known lhs), rhs.run_read s _ (known rhs)]

theorem run_jump (s : Machine) (imm : BitVec 21) (current next : Address)
    (atPC : s.regs.get? .PC = some current) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (current + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (executeScalar (Local.jump imm).lower).run s =
      .ok (.Retire_Success ()) (put s .nextPC (current + imm.signExtend 64)) := by
  have destination := permit_jump s (current + imm.signExtend 64) aligned compressed
  simp only [Local.lower, executeScalar, execute_JAL, get_next_pc, run_bind,
    run_read s .nextPC next atNext, run_read s .PC current atPC]
  rw [show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, destination]
  rfl

private theorem read_mapped {place : Placement} {initial s : Machine} {base p dst : Address}
    (platform : LinuxBoundary place base p dst initial) (stable : Stable place base p initial s)
    (src : GPR) (origin : Address) (known : src.read s = some origin) (off : Address) (width : Nat)
    (validWidth : width = 2 ∨ width = 4 ∨ width = 8) (loan : Span (input p) (origin + off) width)
    (alignment : (origin + off).toNat % width = 0) :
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
    rcases validWidth with rfl | rfl | rfl
    · exact Discv5.RequestMessage.RISCV64.half_vmem_from_RAM status mode atStatus mprv user translation ram alignment
    · exact dword_vmem_from_RAM status mode atStatus mprv user translation ram alignment
    · exact Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mprv user translation ram alignment
  simp only [EStateM.run] at source nativeRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, nativeRead]

theorem run_half {place : Placement} {initial s : Machine} {base p target : Address}
    (platform : LinuxBoundary place base p target initial) (stable : Stable place base p initial s)
    (rf : Registers) (known : agrees s rf) (dst src : GPR) (imm : BitVec 12)
    (loan : Span (input p) (rf src + imm.signExtend 64) 2)
    (aligned : (rf src + imm.signExtend 64).toNat % 2 = 0) :
    (executeScalar (Local.half dst src imm).lower).run s =
      .ok (.Retire_Success ()) (dst.write s ((mappedBytes place.mapping (rf src + imm.signExtend 64) 2).zeroExtend 64)) := by
  have water := read_mapped platform stable src (rf src) (known src) (imm.signExtend 64) 2 (.inl rfl) loan aligned
  have limit : (LeanRV64D.assert ((2 : Nat) ≤b Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29").run s = .ok () s := rfl
  simp only [Local.lower, executeScalar, execute_LOAD, run_bind, limit,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, show Int.toNat (2 : Int) = 2 from rfl]
  rw [show (vmem_read (.Regidx src.number) (imm.signExtend 64) (Int.toNat (2 : Int))
    (.Load .Data) false false false).run s = _ from water]
  dsimp only [run_bind]
  have data : extend_value true (mappedBytes place.mapping (rf src + imm.signExtend 64) 2) =
      (mappedBytes place.mapping (rf src + imm.signExtend 64) 2).zeroExtend 64 := rfl
  have committed : (wX_bits (.Regidx dst.number)
      (extend_value true (mappedBytes place.mapping (rf src + imm.signExtend 64) 2))).run s =
      .ok () (dst.write s ((mappedBytes place.mapping (rf src + imm.signExtend 64) 2).zeroExtend 64)) :=
    dst.run_write s _
  have effect : ((wX_bits (.Regidx dst.number)
      (extend_value true (mappedBytes place.mapping (rf src + imm.signExtend 64) 2)) >>= fun _ =>
        pure RETIRE_SUCCESS) : SailM ExecutionResult).run s =
      .ok (.Retire_Success ()) (dst.write s ((mappedBytes place.mapping (rf src + imm.signExtend 64) 2).zeroExtend 64)) := by
    simp only [run_bind, committed, run_pure, RETIRE_SUCCESS]
  exact effect

theorem run_dword {place : Placement} {initial s : Machine} {base p target : Address}
    (platform : LinuxBoundary place base p target initial) (stable : Stable place base p initial s)
    (rf : Registers) (known : agrees s rf) (dst src : GPR) (imm : BitVec 12)
    (loan : Span (input p) (rf src + imm.signExtend 64) 4)
    (aligned : (rf src + imm.signExtend 64).toNat % 4 = 0) :
    (executeScalar (Local.dword dst src imm).lower).run s =
      .ok (.Retire_Success ()) (dst.write s ((mappedBytes place.mapping (rf src + imm.signExtend 64) 4).zeroExtend 64)) := by
  have water := read_mapped platform stable src (rf src) (known src) (imm.signExtend 64) 4 (.inr (.inl rfl)) loan aligned
  have limit : (LeanRV64D.assert ((4 : Nat) ≤b Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29").run s = .ok () s := rfl
  simp only [Local.lower, executeScalar, execute_LOAD, run_bind, limit,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, show Int.toNat (4 : Int) = 4 from rfl]
  rw [show (vmem_read (.Regidx src.number) (imm.signExtend 64) (Int.toNat (4 : Int))
    (.Load .Data) false false false).run s = _ from water]
  dsimp only [run_bind]
  have data : extend_value true (mappedBytes place.mapping (rf src + imm.signExtend 64) 4) =
      (mappedBytes place.mapping (rf src + imm.signExtend 64) 4).zeroExtend 64 := rfl
  have committed : (wX_bits (.Regidx dst.number)
      (extend_value true (mappedBytes place.mapping (rf src + imm.signExtend 64) 4))).run s =
      .ok () (dst.write s ((mappedBytes place.mapping (rf src + imm.signExtend 64) 4).zeroExtend 64)) :=
    dst.run_write s _
  have effect : ((wX_bits (.Regidx dst.number)
      (extend_value true (mappedBytes place.mapping (rf src + imm.signExtend 64) 4)) >>= fun _ =>
        pure RETIRE_SUCCESS) : SailM ExecutionResult).run s =
      .ok (.Retire_Success ()) (dst.write s ((mappedBytes place.mapping (rf src + imm.signExtend 64) 4).zeroExtend 64)) := by
    simp only [run_bind, committed, run_pure, RETIRE_SUCCESS]
  exact effect

theorem run_word {place : Placement} {initial s : Machine} {base p target : Address}
    (platform : LinuxBoundary place base p target initial) (stable : Stable place base p initial s)
    (rf : Registers) (known : agrees s rf) (dst src : GPR) (imm : BitVec 12)
    (loan : Span (input p) (rf src + imm.signExtend 64) 8)
    (aligned : (rf src + imm.signExtend 64).toNat % 8 = 0) :
    (executeScalar (Local.word dst src imm).lower).run s =
      .ok (.Retire_Success ()) (dst.write s (mappedBytes place.mapping (rf src + imm.signExtend 64) 8)) := by
  have ram := read_mapped platform stable src (rf src) (known src) (imm.signExtend 64) 8 (.inr (.inr rfl)) loan
    aligned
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
  | .add dst .. | .mask dst .. | .half dst .. | .dword dst .. | .word dst ..
  | .shift dst .. | .bitOr dst .. | .upper dst .. => dst ≠ .ra ∧ dst ≠ .a1
  | _ => True

private instance (op : Local) : Decidable op.allowedDest := by
  cases op <;> unfold Local.allowedDest <;> infer_instance

theorem slot_destination (i : Slot) : (localAt i).allowedDest :=
  (by decide +kernel : ∀ slot : Slot, (localAt slot).allowedDest) i

set_option maxHeartbeats 3500000 in
private theorem write_mapped {place : Placement} {initial s : Machine} {base src dst : Address}
    (platform : LinuxBoundary place base src dst initial) (stable : Stable place base src initial s)
    (reg : GPR) (origin : Address) (known : reg.read s = some origin)
    (off : Address) (width : Nat) (valid : width = 4 ∨ width = 8)
    (alignment : (origin + off).toNat % width = 0) (loan : Span (output dst) (origin + off) width)
    (bytes : BitVec (8 * width)) :
    (vmem_write (.Regidx reg.number) off width bytes (.Store .Data) false false false).run s =
      .ok (.Ok true) (writeRAM s (place.backing (origin + off)) width bytes) := by
  have ram := platform.storeRAM s stable _ width valid alignment loan
  have source : (get_transformed_data_addr (.Regidx reg.number) off (.Store .Data) width).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (origin + off))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reg.run_read s _ known,
      run_map, ram.unmasked]
  have nativeWrite : (vmem_write_addr (.Virtaddr (origin + off)) width bytes (.Store .Data) false false false).run s =
      .ok (.Ok true) (writeRAM s (place.backing (origin + off)) width bytes) := by
    rcases valid with rfl | rfl
    · exact virtualWrite4 ram alignment bytes
    · exact virtualWrite8 ram alignment bytes
  simp only [EStateM.run] at source nativeWrite
  simp [vmem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, nativeWrite]

theorem run_storeDword {place : Placement} {initial s : Machine} {base p target : Address}
    (platform : LinuxBoundary place base p target initial) (stable : Stable place base p initial s)
    (rf : Registers) (known : agrees s rf) (src dst : GPR) (imm : BitVec 12)
    (loan : Span (output target) (rf dst + imm.signExtend 64) 4)
    (aligned : (rf dst + imm.signExtend 64).toNat % 4 = 0) :
    (executeScalar (Local.storeDword src dst imm).lower).run s =
      .ok (.Retire_Success ()) (writeRAM s (place.backing (rf dst + imm.signExtend 64)) 4 ((rf src).setWidth 32)) := by
  have writes := write_mapped platform stable dst (rf dst) (known dst) (imm.signExtend 64) 4
    (.inl rfl) aligned loan ((rf src).setWidth 32)
  have assertion : ((LeanRV64D.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb (rf src) ((Int.ofNat (4 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 4) =
      (rf src).setWidth 32 := by
    change ((rf src).extractLsb' 0 32).setWidth 32 = _
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]

  simp only [Local.lower, executeScalar, execute_STORE, run_bind, run_pure,
    show Int.toNat (4 : Int) = 4 from rfl, assertion,
    src.run_read s _ (known src), show sign_extend (m := 64) imm = imm.signExtend 64 from rfl]
  erw [low, writes]
  rfl

theorem run_storeWord {place : Placement} {initial s : Machine} {base p target : Address}
    (platform : LinuxBoundary place base p target initial) (stable : Stable place base p initial s)
    (rf : Registers) (known : agrees s rf) (src dst : GPR) (imm : BitVec 12)
    (loan : Span (output target) (rf dst + imm.signExtend 64) 8)
    (aligned : (rf dst + imm.signExtend 64).toNat % 8 = 0) :
    (executeScalar (Local.storeWord src dst imm).lower).run s =
      .ok (.Retire_Success ()) (writeRAM s (place.backing (rf dst + imm.signExtend 64)) 8 (rf src)) := by
  have writes := write_mapped platform stable dst (rf dst) (known dst) (imm.signExtend 64) 8
    (.inr rfl) aligned loan (rf src)
  have assertion : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb (rf src) ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) =
      rf src := by
    change ((rf src).extractLsb' 0 64).setWidth 64 = _
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    try rfl
  simp only [Local.lower, executeScalar, execute_STORE, run_bind, run_pure,
    show Int.toNat (8 : Int) = 8 from rfl, assertion,
    src.run_read s _ (known src), show sign_extend (m := 64) imm = imm.signExtend 64 from rfl]
  erw [low, writes]
  rfl

end Discv5.ShellEndpoint.LinuxRISCV64
