import ImportedProofs.Discv5ReseedX86_64.Access

namespace Discv5.Reseed.X86_64
open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset caller_outside_delta)

def Audited (scope : BorrowScope) (events : List Event) : Prop :=
  ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)

theorem audit_cons {scope : BorrowScope} {event : Event} {tail : List Event}
    (first : CallAccess scope (ReportedAccess event.1 event.2.1 event.2.2))
    (rest : Audited scope tail) : Audited scope (event :: tail) := by
  intro e member
  rcases List.mem_cons.mp member with rfl | after
  · exact first
  · exact rest e after

theorem prefix_run_audited (base destination : Val) (branch : UInt32) (orig : Cpu)
    (authority : Authority) (entry : Entry base destination branch orig authority)
    (start : Cpu) (pc removed : Nat) (ops : List PrepareOp) (phase : ArgCase)
    (args : phase.Rel orig start) (argsValid : prefixArgs phase ops = true)
    (atPC : start.rip = base + BitVec.ofNat 64 pc)
    (atSP : start.regs.get .rsp = orig.regs.get .rsp - BitVec.ofNat 64 removed)
    (live : start.ms = none) (loaded : WrapperLoaded base branch start.mem)
    (decodes : (prefixOffsets pc ops).map (decode (image branch)) = (ops.map PrepareOp.instr).map some)
    (positions : ∀ position ∈ prefixOffsets pc ops, position ∈ offsets)
    (fits : prefixEnd pc ops ≤ extent) (valid : prefixOk removed ops = true) :
    ∃ events, WrapperPath base branch start events
      ((ops.map PrepareOp.instr).foldl (fun s i => X86.step i s) start) ∧
      Audited (scope base destination orig) events ∧
      events = preparationTrace base orig pc removed ops := by
  induction ops generalizing pc removed start phase with
  | nil => exact ⟨[], .nil _, (fun _ mem => False.elim (List.not_mem_nil mem)), rfl⟩
  | cons op ops ih =>
    simp only [prefixOffsets, List.map_cons, List.cons.injEq] at decodes
    simp only [prefixOk, Bool.and_eq_true] at valid
    simp only [prefixArgs, Bool.and_eq_true] at argsValid
    let i := op.instr
    let next := X86.step i start
    have stepFits : pc + i.len ≤ extent := (prefixEnd_ge (pc + i.len) ops).trans fits
    have member := positions pc (List.mem_cons_self ..)
    have fetched := fetch_loaded base branch start pc i atPC member decodes.1 stepFits loaded
    have ⟨running, nextPC, nextSP, frame⟩ :=
      op.transition orig start atSP live (op.valid_of_ok removed valid.1)
    have relocated : next.rip = base + BitVec.ofNat 64 (pc + i.len) := by
      rw [nextPC, atPC, BitVec.ofNat_add, BitVec.add_assoc]
    have nextLoaded : WrapperLoaded base branch next.mem := by
      have geometry := geometry orig entry.stackBelow
      intro j bound
      have inCode : (wrapperRegion base).Contains (base + BitVec.ofNat 64 j) :=
        caller_region_contains_offset _ entry.wrapperValid j bound
      have outside := caller_outside_delta ⟨locals orig, 152⟩ geometry.localValid _
        (fun h => entry.stackWrapper _ ⟨geometry.localInside.contained _ h, inCode⟩)
      exact (frame _ outside).trans (loaded j bound)
    have nextArgs := op.arg_transition phase orig start live args argsValid.1
    obtain ⟨tail, rest, restAudit, restPublic⟩ := ih next (pc + i.len) (removed + op.consumed)
      (op.nextArgs phase) nextArgs argsValid.2 relocated nextSP running nextLoaded
      decodes.2 (fun j h => positions j (List.mem_cons_of_mem _ h)) fits valid.2
    obtain ⟨accesses, observed, bounds⟩ := op.operand_scope phase base destination branch orig start authority
      entry atSP args argsValid.1 (op.valid_of_ok removed valid.1)
    refine ⟨_, .cons live fetched rfl observed rest, audit_cons
      (wrapper_callAccess authority entry fetched bounds) restAudit, ?_⟩
    have access := Option.some.inj (observed.symm.trans (op.public_observation phase orig start atSP args argsValid.1))
    rw [preparationTrace, atPC, access, restPublic]

theorem setup_audited (base destination : Val) (branch : UInt32) (s : Cpu)
    (authority : Authority) (entry : Entry base destination branch s authority) :
    ∃ events, WrapperPath base branch s events (setup s) ∧ Audited (scope base destination s) events ∧
      events = preparationTrace base s 0 0 prefixOps := by
  have path := prefix_run_audited base destination branch s authority entry s 0 0 prefixOps .active (by simp [ArgCase.Rel]) prefix_args_ok
    (by simpa using entry.pc) (by simp) entry.live entry.wrapperLoaded
    (by rw [prefix_offsets, prefix_instructions, linked_setup_decode])
    (by rw [prefix_offsets]; exact fun p member => List.mem_of_mem_take member)
    (by rw [prefix_end]; decide) prefix_ok
  rw [prefix_instructions] at path
  exact path

def branchTrace (base destination : Val) (s : Cpu) : List Event :=
  [(base + 127#64,⟨.call (.rel (destination - (base + 132#64))),5⟩,
    [⟨true,childStack s,8⟩])]

theorem branch_audited (base destination : Val) (branch : UInt32) (s : Cpu)
    (authority : Authority) (entry : Entry base destination branch s authority) :
    ∃ events, WrapperPath base branch (setup s) events (child base destination s) ∧ Audited (scope base destination s) events ∧
      events = branchTrace base destination s := by
  obtain ⟨live, pc, stack, _, _⟩ := setup_regs s entry.live
  rw [entry.pc] at pc
  let i : Instr := ⟨.call (.rel (destination - (base + 132#64))), 5⟩
  have address : canonical destination = true := by
    have code : (imageRegion destination).Contains destination := by
      have inside := caller_region_contains_offset _ entry.imageValid 0
        (by change 0 < Crypto.X86_64.image.size; decide +kernel)
      simpa [imageRegion] using inside
    exact entry.canonical _ (Or.inl (Or.inr (Or.inl code)))
  obtain ⟨j, decoded, step⟩ := enter_child base destination branch s entry.live entry.pc address entry.linked
  have same : i = j := Option.some.inj (entry.linked.direct.symm.trans decoded)
  subst j
  have actual := fetch_loaded base branch (setup s) 127 i pc (by decide) decoded (by change 132 ≤ 147; decide)
    (setup_loaded base destination branch s authority entry)
  have geo := geometry s entry.stackBelow
  have bounds : dataOwned (scope base destination s)
      [⟨true,(setup s).regs.get .rsp - 8#64,8⟩] := by
    rw [stack]
    apply dataOwned_write
    intro p ⟨j,h,loc⟩
    change p = childStack s + BitVec.ofNat 64 j at loc
    rw [loc]
    exact Or.inl (geo.returnInside.contained _ (caller_region_contains_offset _ geo.returnValid _ h))
  refine ⟨_, .cons live actual step rfl (.nil _), audit_cons
    (wrapper_callAccess authority entry actual bounds) (fun _ h => False.elim (List.not_mem_nil h)), ?_⟩
  rw [pc, stack]
  rfl

theorem suffixSP_ge (up : Nat) (ops : List RestoreOp) : up ≤ suffixSP up ops := by
  induction ops generalizing up with
  | nil => rfl
  | cons op ops ih =>
    exact Nat.le_trans (Nat.le_add_right _ _) (ih _)

theorem RestoreOp.operands (op : RestoreOp) (s orig : Cpu) (base destination : Val) (up : Nat)
    (stack : s.regs.get .rsp = locals orig + BitVec.ofNat 64 up)
    (sp : 664 ≤ (orig.regs.get .rsp).toNat) (fits : up + op.size ≤ 152) :
    ∃ data, wrapperAccesses op.instr s = some data ∧ dataOwned (scope base destination orig) data := by
  cases op with
  | add => exact ⟨[], rfl, dataOwned_nil _⟩
  | pop reg len =>
    refine ⟨[⟨false,s.regs.get .rsp,8⟩], rfl, dataOwned_read ?_⟩
    intro p read
    rw [stack] at read
    have geo := geometry orig sp
    exact Or.inr (Or.inl (geo.localInside.contained _ (access_subregion
      ⟨locals orig,152⟩ geo.localValid false up 8 fits p read)))

theorem original_ret_data (base destination : Val) (branch : UInt32) (s orig : Cpu)
    (authority : Authority) (entry : Entry base destination branch orig authority)
    (stack : s.regs.get .rsp = locals orig + BitVec.ofNat 64 152) :
    dataOwned (scope base destination orig) [⟨false,s.regs.get .rsp,8⟩] := by
  apply dataOwned_read
  intro p read
  rw [stack] at read
  have returnSp : locals orig + 152#64 = orig.regs.get .rsp := BitVec.sub_add_cancel _ _
  change DataByte ⟨false,locals orig + 152#64,8⟩ p at read
  rw [returnSp] at read
  obtain ⟨j,bound,loc⟩ := read
  change p = (originalReturn orig).base + BitVec.ofNat 64 j at loc
  rw [loc]
  exact Or.inl (Or.inr (Or.inr (Or.inl
    (caller_region_contains_offset _ entry.originalReturnValid j bound))))

def RestoreOp.publicOperands (op : RestoreOp) (orig : Cpu) (up : Nat) : List DataAccess :=
  match op with
  | .add => []
  | .pop .. => [⟨false,locals orig + BitVec.ofNat 64 up,8⟩]

theorem RestoreOp.public_observation (op : RestoreOp) (orig s : Cpu) (up : Nat)
    (sp : s.regs.get .rsp = locals orig + BitVec.ofNat 64 up) :
    wrapperAccesses op.instr s = some (op.publicOperands orig up) := by
  cases op with
  | add => rfl
  | pop reg len =>
    simp [RestoreOp.instr, RestoreOp.publicOperands, restoreReg, wrapperAccesses,dataAccesses,sp]

def restorationTrace (base : Val) (orig : Cpu) (pc up : Nat) : List RestoreOp → List Event
  | [] => [(base + BitVec.ofNat 64 pc,ret,[⟨false,locals orig + BitVec.ofNat 64 up,8⟩])]
  | op :: rest =>
    (base + BitVec.ofNat 64 pc,op.instr,op.publicOperands orig up) ::
      restorationTrace base orig (pc + op.instr.len) (up + op.size) rest

theorem suffix_run_audited (base destination : Val) (branch : UInt32) (orig : Cpu) (authority : Authority)
    (entry : Entry base destination branch orig authority) (m : Mem)
    (s : Cpu) (pc up : Nat) (ops : List RestoreOp)
    (atPC : s.rip = base + BitVec.ofNat 64 pc)
    (atSP : s.regs.get .rsp = locals orig + BitVec.ofNat 64 up)
    (live : s.ms = none) (mem : s.mem = m) (loaded : WrapperLoaded base branch m)
    (decodes : (suffixOffsets pc ops).map (decode (image branch)) =
      ((ops.map RestoreOp.instr) ++ [ret]).map some)
    (positions : ∀ position ∈ suffixOffsets pc ops, position ∈ offsets)
    (fits : suffixEnd pc ops + 1 ≤ extent) (valid : ∀ op ∈ ops, op.Valid)
    (spEnd : suffixSP up ops = 152) :
    ∃ events, WrapperPath base branch s events
      (((ops.map RestoreOp.instr) ++ [ret]).foldl (fun s i => X86.step i s) s) ∧
      Audited (scope base destination orig) events ∧
      events = restorationTrace base orig pc up ops := by
  induction ops generalizing pc up s with
  | nil =>
    simp only [suffixOffsets, List.map_cons, List.map_nil, List.nil_append, List.cons.injEq,
      and_true] at decodes
    have fetched := fetch_loaded base branch s pc ret atPC (positions _ (by simp [suffixOffsets]))
      decodes fits (mem.symm ▸ loaded)
    change up = 152 at spEnd
    subst up
    refine ⟨_, .cons live fetched rfl rfl (.nil _), audit_cons
      (wrapper_callAccess authority entry fetched (original_ret_data base destination branch s orig authority entry atSP))
      (fun _ h => False.elim (List.not_mem_nil h)), ?_⟩
    rw [atPC, atSP]
    rfl
  | cons op ops ih =>
    simp only [suffixOffsets, List.map_cons, List.cons_append, List.cons.injEq] at decodes
    let i := op.instr
    let next := X86.step i s
    have stepFits : pc + i.len ≤ extent := (suffixEnd_ge (pc + i.len) ops).trans (by
      have bound : suffixEnd (pc + i.len) ops + 1 ≤ extent := fits
      omega)
    have fetched := fetch_loaded base branch s pc i atPC (positions pc (List.mem_cons_self ..))
      decodes.1 stepFits (mem.symm ▸ loaded)
    have ⟨running, nextPC, nextSP, unchanged⟩ :=
      op.transition s (valid op (List.mem_cons_self ..)) live
    have pc' : next.rip = base + BitVec.ofNat 64 (pc + i.len) := by
      rw [nextPC, atPC, BitVec.ofNat_add, BitVec.add_assoc]
    have sp' : next.regs.get .rsp = locals orig + BitVec.ofNat 64 (up + op.size) := by
      rw [nextSP, atSP, BitVec.ofNat_add, BitVec.add_assoc]
    obtain ⟨tail, rest, restAudit, restPublic⟩ := ih next (pc + i.len) (up + op.size) pc' sp' running
      (unchanged.trans mem) decodes.2 (fun j h => positions j (List.mem_cons_of_mem _ h)) fits
      (fun j h => valid j (List.mem_cons_of_mem _ h)) spEnd
    have stackFit : up + op.size ≤ 152 := (suffixSP_ge (up + op.size) ops).trans_eq spEnd
    obtain ⟨accesses, observed, bounds⟩ := op.operands s orig base destination up atSP entry.stackBelow stackFit
    refine ⟨_, .cons live fetched rfl observed rest, audit_cons
      (wrapper_callAccess authority entry fetched bounds) restAudit, ?_⟩
    have access := Option.some.inj (observed.symm.trans (op.public_observation orig s up atSP))
    rw [restorationTrace, atPC, access, restPublic]

theorem restore_audited (base destination : Val) (branch : UInt32) (s out : Cpu) (authority : Authority)
    (entry : Entry base destination branch s authority)
    (result : CallResult (child base destination s) out (message s)) :
    ∃ events, WrapperPath base branch out events (restore out) ∧ Audited (scope base destination s) events ∧
      events = restorationTrace base s 132 0 suffixOps := by
  obtain ⟨live, pc, stack⟩ := child_result_regs _ _ _ _ entry.live result
  have frame := result_original_frame _ _ _ _ _ _ entry result
  have loaded : WrapperLoaded base branch out.mem := by
    intro j bound
    have inCode := caller_region_contains_offset _ entry.wrapperValid j bound
    exact (frame _ (fun h => entry.keyWrapper _ ⟨h, inCode⟩)
      (fun h => entry.stackWrapper _ ⟨h, inCode⟩)).trans (entry.wrapperLoaded j bound)
  have path := suffix_run_audited base destination branch s authority entry out.mem out 132 0 suffixOps pc
    (by simpa using stack) live rfl loaded
    (by rw [suffix_offsets, suffix_instructions, linked_suffix_decode])
    (by rw [suffix_offsets]; exact fun p member => List.mem_of_mem_drop member)
    (by rw [suffix_end]; decide) suffix_valid suffix_stack
  rw [suffix_instructions] at path
  exact path

end Discv5.Reseed.X86_64
