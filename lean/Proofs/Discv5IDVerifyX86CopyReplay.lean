import Proofs.Discv5IDVerifyX86CopyRun

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (BorrowScope KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Discv5.Copy.X86_64 (Retires Entry Granted Completed Observation fetch memoryImage
  observe loadCounter copyBytes setResult ret iteration iterationExit instructions decode_member)

private theorem read_word {m actual : Mem} (address : Val) (n : Nat)
    (agree : ∀ i < n, actual.read (address + BitVec.ofNat 64 i) = m.read (address + BitVec.ofNat 64 i)) :
    actual.readN address n = m.readN address n := by
  induction n generalizing address with
  | zero => rfl
  | succ n ih =>
    have head : actual.read address = m.read address := by simpa using agree 0 (by omega)
    have tail := ih (address + 1#64) (fun i within => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact agree (1 + i) (by omega))
    simp only [Mem.readN, head]
    exact congrArg (fun v : Val => (v <<< 8) ||| (m.read address).setWidth 64) tail

private theorem copy_step_overlay {s : Cpu} {op : Instr} {outer : BorrowScope} {actual : Mem}
    (member : op ∈ instructions) (live : s.ms = none) (forward : s.flags.df = false)
    (reads : ∀ p n, (observe s op).read = some (p, n) → ∀ i < n, outer.protected (p + BitVec.ofNat 64 i))
    (agree : KeepsBorrowed outer s.mem.read actual.read) :
    let next := step op s
    let actualNext := step op {s with mem := actual}
    actualNext = {next with mem := actualNext.mem} ∧
      KeepsBorrowed outer next.mem.read actualNext.mem.read := by
  have actualLive : ({s with mem := actual} : Cpu).ms = none := live
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · simp only [loadCounter, step_mov_reg_reg .q .rcx .rdx live, step_mov_reg_reg .q .rcx .rdx actualLive]
    exact ⟨rfl, agree⟩
  · by_cases zero : s.regs.rcx = 0
    · rw [iterationExit _ live zero, iterationExit _ actualLive zero]
      exact ⟨rfl, agree⟩
    · have input : outer.protected s.regs.rsi := by
        simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using reads s.regs.rsi 1
          (by simp only [observe, copyBytes, if_neg zero]) 0 (by decide)
      have byte := agree _ input
      rw [iteration _ live forward zero, iteration _ actualLive forward zero]
      refine ⟨rfl, ?_⟩
      intro p held
      change (actual.write s.regs.rdi (actual.read s.regs.rsi)).read p =
        (s.mem.write s.regs.rdi (s.mem.read s.regs.rsi)).read p
      rw [byte]
      by_cases atOutput : p = s.regs.rdi
      · subst p
        simp
      · simpa only [Mem.read_write_ne _ _ _ _ atOutput] using agree p held
  · simp only [setResult, step_mov_reg_reg .q .rax .rdi live, step_mov_reg_reg .q .rax .rdi actualLive]
    exact ⟨rfl, agree⟩
  · have word : actual.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp :=
      read_word _ _ (fun i within => agree _ (reads _ 8 rfl i within))
    by_cases allowed : canonical (s.mem.readSize .q s.regs.rsp) = true
    · have actualAllowed : canonical (actual.readSize .q s.regs.rsp) = true := by rwa [word]
      rw [ret, step_ret_taken live allowed, step_ret_taken actualLive actualAllowed]
      have same : ({s with mem := actual} : Cpu).readMem .q (s.regs.get .rsp) =
          s.readMem .q (s.regs.get .rsp) := word
      rw [same]
      exact ⟨rfl, agree⟩
    · have bad : canonical (s.mem.readSize .q s.regs.rsp) = false := by simpa using allowed
      have actualBad : canonical (actual.readSize .q s.regs.rsp) = false := word.symm ▸ bad
      simp [ret, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readMem, Regs.get, bad, actualBad, Cpu.halt]
      exact agree

/-- Each retirement is preceded by the ambient scheduler's actual memory update. -/
inductive CopySchedule {outer : BorrowScope} (env : Environment outer) (base stop : Val) :
    Nat → Cpu → List Observation → Cpu → Prop where
  | done (tick : Nat) (s : Cpu) : CopySchedule env base stop tick s [] s
  | next {tick : Nat} {s final : Cpu} {instruction : Instr} {tail : List Observation} :
      s.ms = none → s.rip ≠ stop → fetch base {s with mem := env.memory tick s} = some instruction →
      CopySchedule env base stop (tick + 1) (step instruction {s with mem := env.memory tick s}) tail final →
      CopySchedule env base stop tick s (observe {s with mem := env.memory tick s} instruction :: tail) final

private theorem copy_observe_memory (s : Cpu) (m : Mem) (op : Instr) :
    observe {s with mem := m} op = observe s op := by
  unfold observe
  split <;> rfl

private theorem copy_fetch_memory {s : Cpu} {base : Val} {actual : Mem}
    (same : ∀ i < Discv5.Copy.Image.x86_64.length,
      actual.read (base + BitVec.ofNat 64 i) = s.mem.read (base + BitVec.ofNat 64 i)) :
    fetch base {s with mem := actual} = fetch base s := by
  have bytes : memoryImage base actual = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [same i (List.mem_range.mp member)]
  unfold fetch
  change (if (s.rip - base).toNat ∈ _ then Discv5.Copy.X86_64.decode
    ((memoryImage base actual).drop (s.rip - base).toNat) else none) = _
  rw [bytes]

private theorem copy_replay_agreement {s out : Cpu} {base stop : Val} {outer : BorrowScope}
    {events : List Observation} (run : Retires base stop s events out)
    (forward : s.flags.df = false)
    (code : ∀ i < Discv5.Copy.Image.x86_64.length, outer.protected (base + BitVec.ofNat 64 i))
    (reads : ∀ e ∈ events, ∀ p n, e.read = some (p, n) → ∀ i < n, outer.protected (p + BitVec.ofNat 64 i))
    (env : Environment outer) (tick : Nat) (actual : Mem)
    (agree : KeepsBorrowed outer s.mem.read actual.read) :
    ∃ finalMemory : Mem, CopySchedule env base stop tick {s with mem := actual} events {out with mem := finalMemory} ∧
      KeepsBorrowed outer out.mem.read finalMemory.read := by
  induction run generalizing tick actual with
  | done => exact ⟨actual, .done _ _, agree⟩
  | @next s out op tail live running fetched _ ih =>
    let current := {s with mem := actual}
    let before := env.memory tick current
    have observed : KeepsBorrowed outer s.mem.read before.read :=
      fun p held => (env.keeps tick current p held).trans (agree p held)
    have member : op ∈ instructions := by
      dsimp only [fetch] at fetched
      split at fetched
      · exact decode_member fetched
      · contradiction
    have afterDF : (step op s).flags.df = false :=
      (Retires.next (base := base) (returnPC := stop) live running fetched (.done _)).forward forward
    obtain ⟨agreesCPU, agreesMemory⟩ := copy_step_overlay member live forward
      (reads _ List.mem_cons_self) observed
    obtain ⟨final, remainder, kept⟩ := ih afterDF
      (fun e member => reads e (List.mem_cons_of_mem _ member)) (tick + 1)
      (step op {s with mem := before}).mem agreesMemory
    have exactFetch := (copy_fetch_memory (fun i fit => observed _ (code i fit))).trans fetched
    have advances : CopySchedule env base stop (tick + 1) (step op {s with mem := before})
        tail {out with mem := final} := by rwa [agreesCPU]
    refine ⟨final, ?_, kept⟩
    rw [← copy_observe_memory s before op]
    exact CopySchedule.next (s := current) live running exactFetch advances


open Discv5.Baseline (Region)
open Discv5.Copy.X86_64 (code source stack destination continuation readBytes kept)

private theorem contains_offset (r : Region) (valid : r.Valid) {i : Nat} (bound : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : r.base.toNat + i < 2 ^ 64)]
  omega

private theorem copy_read_bytes {a b : Mem} (p : Val) (n : Nat)
    (same : ∀ i < n, a.read (p + BitVec.ofNat 64 i) = b.read (p + BitVec.ofNat 64 i)) :
    readBytes a p n = readBytes b p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [readBytes]
    congr 1
    · simpa using same 0 (by omega)
    · apply ih
      intro i within
      rw [BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact same (1 + i) (by omega)

def CopyAccess (outer : BorrowScope) (event : Observation) : Prop :=
  (∀ i < event.width, outer.protected (event.fetch + BitVec.ofNat 64 i)) ∧
  (∀ p n, event.read = some (p, n) → ∀ i < n, outer.protected (p + BitVec.ofNat 64 i)) ∧
  (∀ p, event.write = some p → outer.exclusive p)

theorem scheduled_copy {g : Discv5.Copy.X86_64.Grants} {s : Cpu} {outer : BorrowScope}
    (entry : Entry g s)
    (held : ∀ p, (code s).Contains p ∨ (source s).Contains p ∨ (stack s).Contains p ∨
      (destination s).Contains p → outer.protected p)
    (writeScoped : ∀ p, g.writable p → outer.exclusive p)
    (env : Environment outer) (tick : Nat) (actual : Mem)
    (agree : KeepsBorrowed outer s.mem.read actual.read) :
    ∃ out events, CopySchedule env s.rip (continuation s) tick {s with mem := actual} events out ∧
      out.rip = continuation s ∧ out.regs.rsp = s.regs.rsp + 8 ∧ out.regs.rax = s.regs.rdi + s.regs.rdx ∧
      kept out = kept s ∧ out.ms = none ∧ out.flags.df = false ∧ events.length = s.regs.rdx.toNat + 4 ∧
      readBytes out.mem s.regs.rdi s.regs.rdx.toNat = readBytes s.mem s.regs.rsi s.regs.rdx.toNat ∧
      (∀ p, outer.protected p → ¬(destination s).Contains p → out.mem.read p = s.mem.read p) ∧
      (∀ e ∈ events, CopyAccess outer e) ∧ (∃ serial, Completed s serial events) := by
  have equal := _root_.X86_64.discv5_copy.equal
  obtain ⟨⟨serial, events, completed, live, length⟩, _, _⟩ := equal.termination g s entry
  obtain ⟨granted, framed⟩ := equal.memorySafety g s serial events entry completed
  obtain ⟨data, endPointer⟩ := equal.reference g s serial events entry completed
  obtain ⟨registers, sp, pc⟩ := equal.abi g s serial events entry completed
  have readHeld : ∀ e ∈ events, ∀ p n, e.read = some (p, n) → ∀ i < n,
      outer.protected (p + BitVec.ofNat 64 i) := by
    intro e member p n reading i within
    exact held _ (.inr (((granted e member).2.1 p n reading i within).1.imp_right Or.inl))
  have codeHeld : ∀ i < Discv5.Copy.Image.x86_64.length,
      outer.protected (s.rip + BitVec.ofNat 64 i) :=
    fun i fit => held _ (.inl (contains_offset (code s) entry.codeValid fit))
  obtain ⟨out, scheduled, keptMemory⟩ :=
    copy_replay_agreement completed.1 entry.dfClear codeHeld readHeld env tick actual agree
  have output : readBytes out s.regs.rdi s.regs.rdx.toNat = readBytes serial.mem s.regs.rdi s.regs.rdx.toNat := by
    apply copy_read_bytes
    intro i within
    exact keptMemory _ (held _ (.inr (.inr (.inr (contains_offset (destination s) entry.destinationValid within)))))
  exact ⟨{serial with mem := out}, events, scheduled, pc, sp, endPointer, registers, live, completed.1.forward entry.dfClear, length,
    output.trans data, (fun p observed outside => (keptMemory p observed).trans (framed p outside)),
    (fun e he => ⟨fun i hi => held _ (.inl ((granted e he).1 i hi).1), readHeld e he,
      fun p stores => writeScoped p ((granted e he).2.2 p stores).2⟩), ⟨serial, completed⟩⟩

open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem Piece.run_scheduled (part : Piece) {layout : LinkLayout} {base : Val} {s : Cpu}
    {parent : Authority} {g : Discv5.Copy.X86_64.Grants} {outer : BorrowScope}
    (pc : s.rip = base + BitVec.ofNat 64 part.setupOffset) (live : s.ms = none)
    (image : loaded (chunks layout) base s) (codeAccess : CodeAuthority (chunks layout) base parent)
    (rights : ScopedAuthority outer parent)
    (imageHeld : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (base + BitVec.ofNat 64 i))
    (grants : DataGrants parent part.setup s)
    (spill : ∀ p, DataByte ⟨true, (execute part.setup s).regs.get .rsp - 8#64, 8⟩ p →
      canonical p = true ∧ parent.writable p)
    (target : canonical (base + BitVec.ofInt 64 (part.edge.destinationOffset layout)) = true)
    (sourceApart : let ready := execute part.setup s
      ∀ i < ready.regs.rdx.toNat, ∀ j < 8,
        ready.regs.rsi + BitVec.ofNat 64 i ≠ ready.regs.rsp - 8#64 + BitVec.ofNat 64 j)
    (admitted : Entry g (part.edge.enter layout base (execute part.setup s)))
    (held : let child := part.edge.enter layout base (execute part.setup s)
      ∀ p, (code child).Contains p ∨ (source child).Contains p ∨ (stack child).Contains p ∨
        (Discv5.Copy.X86_64.destination child).Contains p → outer.protected p)
    (writeScoped : ∀ p, g.writable p → outer.exclusive p)
    (env : Environment outer) (tick : Nat) (actual : Mem)
    (agree : KeepsBorrowed outer s.mem.read actual.read) :
    let ready := execute part.setup s
    let child := part.edge.enter layout base ready
    let setup := parentTrace part.setup s ++
      [(ready.rip, part.edge.branch layout, [⟨true, ready.regs.get .rsp - 8#64, 8⟩])]
    ∃ childMemory out events,
      LinkedSchedule (family base layout) parent env tick {s with mem := actual} setup {child with mem := childMemory} ∧
      CopySchedule env child.rip (continuation child) (tick + setup.length) {child with mem := childMemory} events out ∧
      CopyResult part base ready out ∧ events.length = ready.regs.rdx.toNat + 4 ∧
      (∀ p, outer.protected p → ¬(Discv5.Copy.X86_64.destination child).Contains p →
        (∀ i < 8, p ≠ ready.regs.rsp - 8#64 + BitVec.ofNat 64 i) → out.mem.read p = ready.mem.read p) ∧
      (∀ e ∈ events, CopyAccess outer e) ∧ (∃ serial, Completed child serial events) := by
  let ready := execute part.setup s
  have readyLive := part.setup_live s live
  have setup := path_replay (part.setup_supported layout) pc image codeAccess grants readyLive
  have readyImage := setup.keeps_code ⟨codeAccess.code, codeAccess.separate⟩ image
  have jump := part.edge.replay (part.setup_pc s base live pc) readyLive readyImage codeAccess spill target
  have outerPath := setup.append jump
  obtain ⟨childMemory, prefixRun, agrees⟩ := outerPath.scheduled env rights
    (fun _ i fit => imageHeld i fit) tick actual agree
  obtain ⟨out, events, ran, returned, sp, result, registers, running, forward, size, bytes, frame, access, serial⟩ :=
    scheduled_copy admitted held writeScoped env _ childMemory agrees
  have restored : out.regs.rsp = ready.regs.rsp := by
    rw [sp]
    change ready.regs.get .rsp - 8#64 + 8#64 = ready.regs.rsp
    exact BitVec.sub_add_cancel _ _
  have callFrame (p : Val) (outside : ∀ i < 8, p ≠ ready.regs.rsp - 8#64 + BitVec.ofNat 64 i) :
      (part.edge.enter layout base ready).mem.read p = ready.mem.read p := by
    change (ready.mem.writeSize .q _ _).read p = _
    rw [Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
    exact outside
  have ordered : readBytes (part.edge.enter layout base ready).mem ready.regs.rsi ready.regs.rdx.toNat =
      readBytes ready.mem ready.regs.rsi ready.regs.rdx.toNat := by
    apply copy_read_bytes
    exact fun i within => callFrame _ (sourceApart i within)
  exact ⟨childMemory, out, events, prefixRun, ran,
    ⟨returned.trans (part.return_slot layout base ready), restored, result, registers, bytes.trans ordered, running, forward⟩,
    size, (fun p seen away spillApart => (frame p seen away).trans (callFrame p spillApart)), access, serial⟩

end Discv5.IDVerify.X86_64
