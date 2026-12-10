import Proofs.Discv5NodeAddX86_64StackImage
import Proofs.Discv5NodeAddX86_64StackFence

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (push_effect pop_effect immediate_add immediate_sub read_word_unchanged read_write_word)
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def FrameOp.Matches (i : Instr) : FrameOp → Prop
  | .steady => neutralStack i = true
  | .push r => i.op = .push .q (.reg r)
  | .pop r => i.op = .pop .q (.reg r) ∧ r ≠ .rsp
  | .allocate n => i.op = .bin .sub .q (.reg .rsp) (.imm (BitVec.ofNat 64 n))
  | .release n => i.op = .bin .add .q (.reg .rsp) (.imm (BitVec.ofNat 64 n))
  | .call off => i.op = .call (.rel off)
  | .ret => i.op = .ret

instance (i : Instr) (action : FrameOp) : Decidable (action.Matches i) := by
  cases action <;> simp only [FrameOp.Matches] <;> infer_instance

private def checkFrameForm (site : FrameSite) : Bool :=
  match frameOp site.instruction with
  | none => false
  | some action => decide (action.Matches site.instruction)

theorem frame_form {site : FrameSite} (listed : site ∈ stackSites) {action : FrameOp}
    (h : frameOp site.instruction = some action) : action.Matches site.instruction := by
  have all : stackSites.all checkFrameForm = true := by decide +kernel
  have form := List.all_eq_true.mp all site listed
  simpa only [checkFrameForm, h, decide_eq_true_eq] using form

private theorem ptr_sub_add {root : Val} {depth n : Nat} (fit : n ≤ depth) :
    root - BitVec.ofNat 64 depth + BitVec.ofNat 64 n = root - BitVec.ofNat 64 (depth-n) := by
  have partition : BitVec.ofNat 64 depth = BitVec.ofNat 64 (depth-n) + BitVec.ofNat 64 n := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel fit]
  rw [partition, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem call_retirement (u : Cpu) (off : Val) (len : Nat) (live : u.ms = none)
    (retired : (step ⟨.call (.rel off),len⟩ u).ms = none) :
    step ⟨.call (.rel off),len⟩ u =
      (u.push .q (u.rip + BitVec.ofNat 64 len)).setRip (u.rip + BitVec.ofNat 64 len + off) := by
  have canonicalTarget : canonical (u.rip + BitVec.ofNat 64 len + off) = true := by
    apply Classical.byContradiction
    intro bad
    simp [step, Cpu.stopped, live, Cpu.halt, bad] at retired
  simp [step, Cpu.stopped, live, canonicalTarget]

private theorem return_retirement (u : Cpu) (len : Nat) (live : u.ms = none)
    (retired : (step ⟨.ret,len⟩ u).ms = none) :
    step ⟨.ret,len⟩ u = (u.setReg .q .rsp (u.regs.rsp + 8#64)).setRip (u.mem.readSize .q u.regs.rsp) := by
  have canonicalTarget : canonical (u.mem.readSize .q u.regs.rsp) = true := by
    apply Classical.byContradiction
    intro bad
    simp [step, Cpu.stopped, live, Cpu.halt, Cpu.readMem, Regs.get, bad] at retired
  simp [step, Cpu.stopped, live, Cpu.readMem, Regs.get, canonicalTarget, Cpu.setReg, Cpu.setRip]

/-- The protected links translate the graph's two possible levels of native
CALL into actual words stored by the machine. -/
def ExecutingFrame (root u : Cpu) (site : FrameSite) : Prop :=
  u.rip = root.rip + site.pc.offset ∧
  u.regs.rsp = root.regs.rsp - BitVec.ofNat 64 site.pc.depth ∧
  ∀ l ∈ site.pc.links, u.mem.readSize .q (root.regs.rsp - BitVec.ofNat 64 l.slotDepth) = root.rip + l.offset

private theorem frame_text_outside {s u : Cpu} {d : Val}
    (wherePC : u.rip = s.rip + d) (above : Image.x86_64.length ≤ d.toNat) :
    ¬(callerCode s).Contains u.rip := by
  intro inside
  change s.rip.toNat ≤ u.rip.toNat ∧ u.rip.toNat < s.rip.toNat + Image.x86_64.length at inside
  have rel : u.rip - s.rip = d := by rw [wherePC, BitVec.add_comm, BitVec.add_sub_cancel]
  have delta := BitVec.toNat_sub_of_le inside.1
  rw [rel] at delta
  omega

private theorem protect_current_links {g : Grants} {s u : Cpu} {prior : List Access}
    (entry : Entry g s enr) {site : FrameSite} (listed : site ∈ stackSites)
    (ready : ExecutingFrame s u site) (priorRun : Replay s.rip (continuation s) s prior u)
    (fetched : linkedFetch s.rip u = some site.instruction) (live : u.ms = none)
    (inside : u.rip ≠ continuation s) (df : u.flags.df = false) :
    ∀ l ∈ site.pc.links, (step site.instruction u).mem.readSize .q (s.regs.rsp - BitVec.ofNat 64 l.slotDepth) = s.rip + l.offset := by
  intro l linked
  rw [← ready.2.2 l linked]
  apply read_word_unchanged
  intro j bound
  apply native_step_write_frame live df (linked_fetch_supported _ _ _ fetched)
  intro a width write k kFit eq
  rcases frame_graph_link_fence listed linked with ⟨depth, off⟩ | writeFree
  · have extended := priorRun.append (Replay.next live inside fetched (.done _))
    have fenced := native_prefix_frame_granted entry extended _ (List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨_, _, _, _, fence⟩ := fenced.2.2 a width write k kFit
    have outside := frame_text_outside ready.1 off
    apply outside
    rcases fence with caller | linkByte
    · simpa only [observed_pc] using caller
    · exfalso
      apply linkByte
      rw [← eq, depth]
      have valid := (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1
      exact Discv5.Bucket.X86_64.offset_in valid bound
  · rw [no_observed_write _ _ writeFree] at write
    contradiction

private theorem outer_link_unchanged {g : Grants} {s u : Cpu} {prior : List Access}
    (entry : Entry g s enr) (priorRun : Replay s.rip (continuation s) s prior u) :
    u.mem.readSize .q s.regs.rsp = continuation s := by
  apply read_word_unchanged
  intro j bound
  have member : returnSlot s ∈ readRegions s := by simp [readRegions]
  have contains := Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) bound
  apply native_prefix_write_frame entry priorRun
  intro r listed hit
  simp only [writeRegions, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · have distinct : returnSlot s ≠ stack s := by
      intro eq
      have different : (8 : Nat) = 192 := congrArg Region.size eq
      omega
    exact entry.stackSeparate _ (List.mem_append_left _ member) distinct _ hit contains
  · exact entry.portableSeparate _ (by simp) _ (by simp) _ hit contains
  · exact entry.portableSeparate _ (by simp) _ (by simp) _ hit contains

private theorem set_rsp_q (s : Cpu) (v : Val) : (s.setReg .q .rsp v).regs.rsp = v := by
  simp [Cpu.setReg, Regs.get, Regs.set, Value.writeView_q]

private theorem set_other_rsp (s : Cpu) (r : GPR) (v : Val) (other : r ≠ .rsp) :
    (s.setReg .q r v).regs.rsp = s.regs.rsp := by
  cases r <;> simp_all [Cpu.setReg, Regs.set]

private theorem neutral_targets_relative (s : Cpu) (off : Val) (i : Instr) :
    neutralSuccessors (s.rip+off) i = (neutralSuccessors off i).map (s.rip+·) := by
  unfold neutralSuccessors
  split <;> simp [BitVec.add_assoc]

private theorem instruction_with_form (i : Instr) (op : Op) (shape : i.op = op) :
    i = ⟨op, i.len⟩ := by
  cases i
  cases shape
  rfl

def FrameProgress (root u : Cpu) : Prop :=
  (u.rip = continuation root ∧ u.regs.rsp = root.regs.rsp+8#64) ∨
    ∃ site ∈ stackSites, ExecutingFrame root u site

theorem transfer_stack_frame {g : Grants} {s u : Cpu} {prior : List Access}
    (entry : Entry g s enr) {site : FrameSite} (listed : site ∈ stackSites)
    (ready : ExecutingFrame s u site) (priorRun : Replay s.rip (continuation s) s prior u)
    (fetched : linkedFetch s.rip u = some site.instruction) (live : u.ms = none)
    (inside : u.rip ≠ continuation s) (df : u.flags.df = false)
    (retired : (step site.instruction u).ms = none) :
    FrameProgress s (step site.instruction u) := by
  obtain ⟨moves, movesEq⟩ := frame_graph_next listed
  cases actionEq : frameOp site.instruction with
  | none => simp [successors, actionEq] at movesEq
  | some action =>
    have form := frame_form listed actionEq
    have kept := protect_current_links entry listed ready priorRun fetched live inside df
    have advance (loc : FrameLocation) (edge : loc ∈ (successors site).getD [])
        (pc : (step site.instruction u).rip = s.rip + loc.offset)
        (sp : (step site.instruction u).regs.rsp = s.regs.rsp - BitVec.ofNat 64 loc.depth)
        (links : ∀ l ∈ loc.links, (step site.instruction u).mem.readSize .q
          (s.regs.rsp - BitVec.ofNat 64 l.slotDepth) = s.rip + l.offset) :
        FrameProgress s (step site.instruction u) := by
      obtain ⟨target, member, same⟩ := frame_graph_successor listed edge
      exact Or.inr ⟨target, member, by unfold ExecutingFrame; rw [same]; exact ⟨pc,sp,links⟩⟩
    let next := site.pc.offset + BitVec.ofNat 64 site.instruction.len
    cases action with
    | steady =>
      have neutral : neutralStack site.instruction = true := form
      have relative := neutral_control u site.instruction live df neutral
      rw [ready.1, neutral_targets_relative] at relative
      obtain ⟨off, branch, eq⟩ := List.mem_map.mp relative
      refine advance {site.pc with offset := off} ?_ eq.symm ?_ kept
      · simp only [successors, actionEq, Option.getD_some]
        exact List.mem_map.mpr ⟨off, branch, rfl⟩
      · rw [neutral_stack_effect _ _ live df neutral, ready.2.1]
    | push reg =>
      have executed : step site.instruction u = (u.push .q (u.regs.get reg)).setRip
          (u.rip+BitVec.ofNat 64 site.instruction.len) := by
        calc
          step site.instruction u = step ⟨.push .q (.reg reg),site.instruction.len⟩ u :=
            congrArg (fun i => step i u) (instruction_with_form _ _ form)
          _ = _ := push_effect u reg _ live
      refine advance ⟨next,site.pc.depth+8,site.pc.links⟩ ?_ ?_ ?_ kept
      · simp [next, successors, actionEq]
      · rw [executed]; change u.rip + _ = _
        rw [ready.1, BitVec.add_assoc] <;> rfl
      · rw [executed]
        change ((u.writeMem .q _ _).setReg .q .rsp (u.regs.rsp-8#64)).regs.rsp = _
        rw [set_rsp_q, ready.2.1, BitVec.sub_sub, BitVec.ofNat_add]
        all_goals rfl
    | pop reg =>
      obtain ⟨pop, notStack⟩ := form
      have enough : 8 ≤ site.pc.depth := by
        apply Classical.byContradiction
        intro no
        have bad : site.pc.depth < 8 := by omega
        simp [successors, actionEq, bad] at movesEq
      have executed : step site.instruction u = ((u.setReg .q .rsp (u.regs.rsp + 8#64)).setReg .q reg
          (u.mem.readSize .q u.regs.rsp)).setRip (u.rip+BitVec.ofNat 64 site.instruction.len) := by
        calc
          step site.instruction u = step ⟨.pop .q (.reg reg),site.instruction.len⟩ u :=
            congrArg (fun i => step i u) (instruction_with_form _ _ pop)
          _ = _ := pop_effect u reg _ live
      refine advance ⟨next,site.pc.depth-8,site.pc.links⟩ ?_ ?_ ?_ kept
      · simp [next, successors, actionEq, show ¬site.pc.depth < 8 by omega]
      · rw [executed]; change u.rip + _ = _
        rw [ready.1, BitVec.add_assoc] <;> rfl
      · rw [executed]
        change ((u.setReg .q .rsp (u.regs.rsp + 8#64)).setReg .q reg _).regs.rsp = _
        rw [set_other_rsp _ _ _ notStack, set_rsp_q, ready.2.1]
        exact ptr_sub_add enough
    | allocate n =>
      have executed : step site.instruction u =
          (((u.setFlags (Flags.sub .q u.regs.rsp (BitVec.ofNat 64 n) u.flags)).setReg .q .rsp
            (u.regs.rsp-BitVec.ofNat 64 n)).setRip (u.rip+BitVec.ofNat 64 site.instruction.len)) := by
        calc
          step site.instruction u = step ⟨.bin .sub .q (.reg .rsp) (.imm (BitVec.ofNat 64 n)),site.instruction.len⟩ u :=
            congrArg (fun i => step i u) (instruction_with_form _ _ form)
          _ = _ := immediate_sub u .rsp _ _ live
      refine advance ⟨next,site.pc.depth+n,site.pc.links⟩ ?_ ?_ ?_ kept
      · simp [next, successors, actionEq]
      · rw [executed]; change u.rip + _ = _
        rw [ready.1, BitVec.add_assoc] <;> rfl
      · rw [executed]
        change ((u.setFlags _).setReg .q .rsp (u.regs.rsp-BitVec.ofNat 64 n)).regs.rsp = _
        rw [set_rsp_q, ready.2.1, BitVec.sub_sub, BitVec.ofNat_add]
    | release n =>
      have enough : n ≤ site.pc.depth := by
        apply Classical.byContradiction
        intro no
        have bad : site.pc.depth < n := by omega
        simp [successors, actionEq, bad] at movesEq
      have executed : step site.instruction u =
          (((u.setFlags (Flags.add .q u.regs.rsp (BitVec.ofNat 64 n) u.flags)).setReg .q .rsp
            (u.regs.rsp+BitVec.ofNat 64 n)).setRip (u.rip+BitVec.ofNat 64 site.instruction.len)) := by
        calc
          step site.instruction u = step ⟨.bin .add .q (.reg .rsp) (.imm (BitVec.ofNat 64 n)),site.instruction.len⟩ u :=
            congrArg (fun i => step i u) (instruction_with_form _ _ form)
          _ = _ := immediate_add u .rsp _ _ live
      refine advance ⟨next,site.pc.depth-n,site.pc.links⟩ ?_ ?_ ?_ kept
      · simp [next, successors, actionEq, show ¬site.pc.depth < n by omega]
      · rw [executed]; change u.rip + _ = _
        rw [ready.1, BitVec.add_assoc] <;> rfl
      · rw [executed]
        change ((u.setFlags _).setReg .q .rsp (u.regs.rsp+BitVec.ofNat 64 n)).regs.rsp = _
        rw [set_rsp_q, ready.2.1]
        exact ptr_sub_add enough
    | call off =>
      have instruction := instruction_with_form site.instruction _ form
      have executed : step site.instruction u = (u.push .q (u.rip + BitVec.ofNat 64 site.instruction.len)).setRip
          (u.rip + BitVec.ofNat 64 site.instruction.len + off) := by
        have effect := call_retirement u off site.instruction.len live (by rwa [← instruction])
        exact (congrArg (fun i => step i u) instruction).trans effect
      have slot : u.regs.rsp - 8#64 = s.regs.rsp - BitVec.ofNat 64 (site.pc.depth+8) := by
        rw [ready.2.1, BitVec.sub_sub, BitVec.ofNat_add]
        all_goals rfl
      refine advance ⟨next+off,site.pc.depth+8,⟨next,site.pc.depth+8⟩ :: site.pc.links⟩ ?_ ?_ ?_ ?_
      · simp [next, successors, actionEq]
      · rw [executed]; change u.rip + _ + off = _
        simp only [next, ready.1, BitVec.add_assoc]
      · rw [executed]
        change ((u.writeMem .q _ _).setReg .q .rsp (u.regs.rsp-8#64)).regs.rsp = _
        rw [set_rsp_q, slot]
      · intro l linked
        rcases List.mem_cons.mp linked with rfl | before
        · rw [executed]
          change (u.mem.writeSize .q (u.regs.rsp-8#64) _).readSize .q
              (s.regs.rsp - BitVec.ofNat 64 (site.pc.depth+8)) = _
          rw [← slot, read_write_word, ready.1, BitVec.add_assoc] <;> rfl
        · exact kept l before
    | ret =>
      have instruction := instruction_with_form site.instruction _ form
      have executed : step site.instruction u = (u.setReg .q .rsp (u.regs.rsp + 8#64)).setRip
          (u.mem.readSize .q u.regs.rsp) := by
        have effect := return_retirement u site.instruction.len live (by rwa [← instruction])
        exact (congrArg (fun i => step i u) instruction).trans effect
      cases linkEq : site.pc.links with
      | nil =>
        have depth : site.pc.depth = 0 := by
          apply Classical.byContradiction
          intro no
          simp [successors, actionEq, linkEq, no] at movesEq
        have ptr : u.regs.rsp = s.regs.rsp := by simp [ready.2.1, depth]
        refine Or.inl ⟨?_, ?_⟩
        · rw [executed]; change u.mem.readSize .q u.regs.rsp = _
          rw [ptr]
          exact outer_link_unchanged entry priorRun
        · rw [executed]; change (u.setReg .q .rsp (u.regs.rsp + 8#64)).regs.rsp = _
          rw [set_rsp_q, ptr]
      | cons top below =>
        have config : site.pc.depth = top.slotDepth ∧ 8 ≤ site.pc.depth := by
          apply Classical.byContradiction
          intro no
          simp [successors, actionEq, linkEq, no] at movesEq
        refine advance ⟨top.offset,site.pc.depth-8,below⟩ ?_ ?_ ?_ ?_
        · simp [successors, actionEq, linkEq, config, show 8 ≤ top.slotDepth from config.1 ▸ config.2]
        · rw [executed]; change u.mem.readSize .q u.regs.rsp = _
          rw [ready.2.1, config.1]
          apply ready.2.2
          rw [linkEq]
          exact List.mem_cons_self
        · rw [executed]; change (u.setReg .q .rsp (u.regs.rsp + 8#64)).regs.rsp = _
          rw [set_rsp_q, ready.2.1]
          exact ptr_sub_add config.2
        · intro l present
          apply kept
          rw [linkEq]
          exact List.mem_cons_of_mem _ present

end Discv5.NodeAdd.X86_64
