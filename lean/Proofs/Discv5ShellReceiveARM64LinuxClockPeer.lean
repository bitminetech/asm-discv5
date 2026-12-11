import Proofs.Discv5ShellReceiveARM64LinuxEndpointPeer

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Within Span)
open Discv5.ShellNow.ARM64.Linux (Completion)

private def clockLocalForms : Instr → Bool
  | .ldp .W64 false _ _ _ => true
  | .ldr .. | .ldp .. | .str .. | .stp .. => false
  | _ => true

def clockKind (i : Instr) : Bool :=
  decide (i = .system false 0) || (supportedKind i && clockLocalForms i)

private theorem clock_kinds : ∀ i : Fin 17,
    clockKind Discv5.ShellNow.ARM64.Linux.instructions[i.val]! = true := by decide +kernel

theorem clock_obs_pc (c : Completion) (i : Instr) (s : State) :
    (Discv5.ShellNow.ARM64.Linux.observe c i s).pc = s.pc := by
  unfold Discv5.ShellNow.ARM64.Linux.observe
  split <;> rfl

private theorem clock_obs_patch (c : Completion) (i : Instr) (s : State) (a : Address) (b : BitVec 8) :
    Discv5.ShellNow.ARM64.Linux.observe c i (patch s a b) = Discv5.ShellNow.ARM64.Linux.observe c i s := by
  unfold Discv5.ShellNow.ARM64.Linux.observe
  split <;> simp only [patch_pc, patch_readReg64, patch_addr]

theorem clock_site (c : Completion) {entry current : State} {ins : Instr}
    (valid : Region.Valid ⟨entry.pc, 68⟩)
    (loaded : Discv5.ShellNow.ARM64.Linux.ImageLoaded entry.pc current.mem)
    (fetched : (Discv5.ShellNow.ARM64.Linux.program entry.pc c).fetchMem current.mem current.pc = some ins)
    (granted : Discv5.ShellNow.ARM64.Linux.Granted entry (Discv5.ShellNow.ARM64.Linux.observe c ins current)) :
    clockKind ins = true := by
  have aligned : entry.pc.toNat % 4 = 0 := by
    have := (loaded 0).1
    simpa [Discv5.ShellNow.ARM64.Linux.sitePC] using this
  have inside := granted.1 0 (by decide)
  rw [clock_obs_pc, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at inside
  obtain ⟨i, pc⟩ := site_of_pc (count := 17) valid aligned (aligned_fetch fetched) inside
  have decode := Discv5.ShellNow.ARM64.Linux.fetch_at c loaded i
  rw [show Discv5.ShellNow.ARM64.Linux.sitePC entry.pc i.val = current.pc from pc.symm, fetched] at decode
  rw [Option.some.inj decode]
  exact clock_kinds i

private theorem clock_memory_patch (c : Completion) (m : Memory) (a p : Address) (b : BitVec 8)
    (apart : Apart a p 16) :
    c.memory (m.write8 a b) p = (c.memory m p).write8 a b := by
  cases reply : c.reply with
  | time sample =>
    simp only [Completion.memory, reply]
    have subsecond : Apart a (p + 8#64) 8 := apart_suffix apart (off := 8) (by decide)
    rw [patch_write64 _ _ _ _ _ (apart_prefix apart (by decide)), patch_write64 _ _ _ _ _ subsecond]
  | error errno positive bounded =>
    simp only [Completion.memory, reply]
    induction c.partialWrites generalizing m with
    | nil => rfl
    | cons pair rest ih =>
      simp only [List.foldl_cons]
      rw [Discv5.StoreBE.ARM64.write8_commute _ _ _ _ _ (Ne.symm (apart pair.1.val pair.1.isLt))]
      exact ih _

theorem clock_eval_eq (base : Address) (c : Completion) (s : State) :
    (Discv5.ShellNow.ARM64.Linux.program base c).evalInst (.system false 0) s =
      Discv5.ShellNow.ARM64.Linux.clockBoundary c s := by
  change evalSvc (Discv5.ShellNow.ARM64.Linux.clockBoundary c) s = _
  unfold evalSvc Discv5.ShellNow.ARM64.Linux.clockBoundary
  split
  · rename_i valid
    have restored := Discv5.ShellNow.ARM64.Linux.restore_frozen c s.sp s.mem valid.2.2.2
    change { ((s.setMem (c.memory s.mem s.sp)).writeReg64 .x0 c.reply.status).advancePC with
      mem := ⟨fun a => if (s.mem.perm a).frozen then s.mem.cells a else (c.memory s.mem s.sp).cells a⟩,
      tpidrEl0 := s.tpidrEl0, symtab := s.symtab } =
        ((s.setMem (c.memory s.mem s.sp)).writeReg64 .x0 c.reply.status).advancePC
    rw [restored]
    rfl
  · rename_i invalid
    simp only [State.setStatus, ite_self]

private theorem clock_step_trap (base : Address) (c : Completion) (s : State) (peer : Address)
    (b : BitVec 8) (span : Apart peer (s.readReg64 .x1) 16) :
    (Discv5.ShellNow.ARM64.Linux.program base c).evalInst (.system false 0) (patch s peer b) =
      patch ((Discv5.ShellNow.ARM64.Linux.program base c).evalInst (.system false 0) s) peer b := by
  rw [clock_eval_eq, clock_eval_eq]
  unfold Discv5.ShellNow.ARM64.Linux.clockBoundary
  have permission : (patch s peer b).mem.canWrite s.sp 16 = s.mem.canWrite s.sp 16 :=
    patch_allPerm _ _ _ _ _ _
  simp only [patch_readReg64, show (patch s peer b).sp = s.sp from rfl, permission]
  split
  · rename_i valid
    have stack := valid.2.2.1
    have apartStack : Apart peer s.sp 16 := stack ▸ span
    simp only [show (patch s peer b).mem = s.mem.write8 peer b from rfl,
      clock_memory_patch c s.mem peer s.sp b apartStack]
    rfl
  · rfl

private theorem clock_trap_frame (base : Address) (c : Completion) (s : State) (a : Address)
    (away : ¬ Within (s.readReg64 .x1) 16 a) :
    ((Discv5.ShellNow.ARM64.Linux.program base c).evalInst (.system false 0) s).mem.cells a = s.mem.cells a := by
  rw [clock_eval_eq]
  unfold Discv5.ShellNow.ARM64.Linux.clockBoundary
  split
  · rename_i valid
    exact (Discv5.ShellNow.ARM64.Linux.memory_frame c s.sp s.mem).1 a (valid.2.2.1 ▸ away)
  · rfl

theorem clock_ordinary {ins : Instr} (kind : clockKind ins = true)
    (normal : ins ≠ .system false 0) : supportedKind ins = true := by
  have ordinary : (supportedKind ins && clockLocalForms ins) = true := by
    simpa only [clockKind, decide_eq_false normal, Bool.false_or] using kind
  exact (Bool.and_eq_true_iff.mp ordinary).1

theorem clock_only_reads {c : Completion} {ins : Instr} {s : State}
    {p : Address} {width : Nat} (kind : clockKind ins = true)
    (read : (Discv5.ShellSockaddr.ARM64.observe ins s).read = some (p,width)) :
    (Discv5.ShellNow.ARM64.Linux.observe c ins s).read = some (p,width) := by
  cases ins <;> simp only [Discv5.ShellSockaddr.ARM64.observe] at read <;> try contradiction
  case ldr => simp [clockKind, clockLocalForms] at kind
  case ldp w signed rt1 rt2 mode =>
    cases w <;> cases signed <;> simp_all [clockKind, clockLocalForms, supportedKind, Discv5.ShellNow.ARM64.Linux.observe, RegWidth.bits]

private theorem clock_no_store {ins : Instr} {s : State}
    (kind : clockKind ins = true) :
    (Discv5.ShellSockaddr.ARM64.observe ins s).write = none := by
  cases ins <;> try rfl
  case str => simp [clockKind, clockLocalForms] at kind
  case stp => simp [clockKind, clockLocalForms] at kind

theorem clock_image_step (c : Completion) {entry current : State} {ins : Instr}
    (checked : Discv5.ShellNow.ARM64.Linux.Entry entry)
    (loaded : Discv5.ShellNow.ARM64.Linux.ImageLoaded entry.pc current.mem)
    (granted : Discv5.ShellNow.ARM64.Linux.Granted entry (Discv5.ShellNow.ARM64.Linux.observe c ins current))
    (kind : clockKind ins = true) :
    Discv5.ShellNow.ARM64.Linux.ImageLoaded entry.pc
      ((Discv5.ShellNow.ARM64.Linux.program entry.pc c).evalInst ins current).mem := by
  let p := Discv5.ShellNow.ARM64.Linux.program entry.pc c
  intro site
  obtain ⟨align, executable, word⟩ := loaded site
  have stable (j : Nat) (fit : j < 4) :
      (p.evalInst ins current).mem.cells
        (Discv5.ShellNow.ARM64.Linux.sitePC entry.pc site.val + BitVec.ofNat 64 j) =
      current.mem.cells (Discv5.ShellNow.ARM64.Linux.sitePC entry.pc site.val + BitVec.ofNat 64 j) := by
    by_cases isTrap : ins = .system false 0
    · subst ins
      apply clock_trap_frame
      have inCode : Within entry.pc 68
          (Discv5.ShellNow.ARM64.Linux.sitePC entry.pc site.val + BitVec.ofNat 64 j) :=
        ⟨4 * site.val + j, by have := site.isLt; omega, by
          rw [Discv5.ShellNow.ARM64.Linux.sitePC, BitVec.add_assoc, BitVec.ofNat_add]⟩
      have syscall := granted.2.2.2 _ rfl
      have stack : current.readReg64 .x1 = Discv5.ShellNow.ARM64.Linux.buffer entry := syscall.2.2.1
      rw [stack]
      exact checked.codeApart _ inCode
    · exact supported_memory_frame p current ins _ (clock_ordinary kind isTrap)
        (fun _ _ write => by rw [clock_no_store kind] at write; cases write)
  exact ⟨align, (Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ stable).trans executable,
    (Discv5.ENREndpoint.ARM64.read32_same _ stable).trans word⟩

theorem clock_segment_patch {entry s t : State} {trace : List Discv5.ShellNow.ARM64.Linux.Observation}
    {peer : Address} (c : Completion) (checked : Discv5.ShellNow.ARM64.Linux.Entry entry)
    (segment : Discv5.ShellNow.ARM64.Linux.Prefix entry.pc (continuation entry) c s trace t)
    (loaded : Discv5.ShellNow.ARM64.Linux.ImageLoaded entry.pc s.mem)
    (safe : ∀ o ∈ trace, Discv5.ShellNow.ARM64.Linux.Granted entry o)
    (codeApart : Apart peer entry.pc 68)
    (bufferApart : Apart peer (Discv5.ShellNow.ARM64.Linux.buffer entry) 16)
    (byte : BitVec 8) :
    Discv5.ShellNow.ARM64.Linux.Prefix entry.pc (continuation entry) c
      (patch s peer byte) trace (patch t peer byte) := by
  induction segment with
  | empty => exact .empty _
  | @next current last ins tail live inside fetch rest ih =>
    let p := Discv5.ShellNow.ARM64.Linux.program entry.pc c
    have granted := safe (Discv5.ShellNow.ARM64.Linux.observe c ins current) (by simp)
    have kind := clock_site c checked.codeValid loaded fetch granted
    have fetched := (patch_fetch p current peer byte (by
      rw [← clock_obs_pc c ins current]
      exact subspan_apart codeApart granted.1)).trans fetch
    have commuted :
        p.evalInst ins (patch current peer byte) = patch (p.evalInst ins current) peer byte := by
      by_cases isTrap : ins = .system false 0
      · subst ins
        have syscall := granted.2.2.2 _ rfl
        have stack : current.readReg64 .x1 = Discv5.ShellNow.ARM64.Linux.buffer entry := syscall.2.2.1
        exact clock_step_trap entry.pc c current peer byte (stack.symm ▸ bufferApart)
      · exact supported_patch p current peer byte ins (clock_ordinary kind isTrap)
          (fun addr width read => subspan_apart bufferApart
            (granted.2.2.1 addr width (clock_only_reads kind read)).1)
          (fun _ _ write => by rw [clock_no_store kind] at write; cases write)
    have nextImage := clock_image_step c checked loaded granted kind
    have after := ih nextImage (fun o member => safe o (by simp [member]))
    rw [← commuted] at after
    rw [← clock_obs_patch c ins current peer byte]
    exact .next live inside fetched after

end Discv5.ShellReceive.ARM64.Linux
