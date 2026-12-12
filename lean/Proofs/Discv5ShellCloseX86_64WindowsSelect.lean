import Proofs.Discv5ShellCloseX86_64WindowsPrologue
import Proofs.Discv5ShellCloseX86_64WindowsBranch
import Proofs.Discv5ShellCloseX86_64MacOSBranch

namespace Discv5.ShellClose.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellClose.Windows (Context Lifecycle)
open Discv5.ShellClose.Linux (closed)
open Discv5.ShellClose.X86_64.MacOS (Writes contextArg context_effect)
open Discv5.Bucket.X86_64 (spillAddress spills read_word_unchanged)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 5500
set_option maxHeartbeats 1200000

theorem advanceSite (base : Val) (source next : Site) (length : Val)
    (offset : source.offset + length = next.offset) :
    source.pc base + length = next.pc base := by
  simp only [Site.pc, BitVec.add_assoc, offset]

theorem frameContextWord {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) (offset : Nat) (fits : offset + 8 ≤ 64) :
    (spills s 6).readSize .q ((context s).base + BitVec.ofNat 64 offset) =
      s.mem.readSize .q ((context s).base + BitVec.ofNat 64 offset) := by
  apply read_word_unchanged
  intro j fit
  apply spillOut entry 6 (by decide)
  intro inside
  apply entry.frameContextApart _ inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have valid := entry.valid (context s) (by simp)
  exact region_offset _ valid _ (by change offset+j < 64; omega)

def checkedMem (u : Cpu) (displacement immediate : Val) (next : Val) : Cpu :=
  {u with
    flags := Flags.sub .q (u.mem.readSize .q (u.regs.rbx + displacement)) immediate u.flags
    rip := next}

theorem compareMem {g : Grants} {targets : ImportTargets} {c : Context} {replies : Replies}
    {s u : Cpu} (entry : Entry g targets c s) (writes : Writes (allowedWrites s) s.mem u.mem)
    (site next : Site) (disp immediate : Val)
    (live : u.ms = none) (pc : u.rip = site.pc s.rip)
    (op : site.instruction = ⟨.bin .cmp .q (.mem {base := some .rbx, disp := disp}) (.imm immediate), 5⟩)
    (stepPC : site.offset + 5#64 = next.offset) :
    CertifiedReplay s targets replies u [observe u site.instruction] [] (checkedMem u disp immediate (next.pc s.rip)) := by
  apply executeSite entry writes site pc live
  rw [op, step_cmp_mem_imm .q _ immediate live rfl]
  have ea : ({base := some .rbx, disp := disp} : Ea).addr u (u.rip + 5#64) = u.regs.rbx + disp := by
    simp [Ea.addr, Ea.offset, Regs.get]
  have immediateFull : Value.trunc .q immediate = immediate := BitVec.and_allOnes
  rw [ea, immediateFull]
  change ({u with flags := Flags.sub .q (u.mem.readSize .q (u.regs.rbx + disp)) immediate u.flags, rip := u.rip + 5#64} : Cpu) = _
  rw [pc, advanceSite s.rip site next _ stepPC]
  rfl

def branchTo (u : Cpu) (cc : Cc) (taken next : Val) : Cpu :=
  u.setRip (if cc.eval u.flags then taken else next)

theorem executeBranch {g : Grants} {targets : ImportTargets} {c : Context} {replies : Replies}
    {s u : Cpu} (entry : Entry g targets c s) (writes : Writes (allowedWrites s) s.mem u.mem)
    (site taken next : Site) (cc : Cc) (delta : Val)
    (live : u.ms = none) (pc : u.rip = site.pc s.rip)
    (op : site.instruction = ⟨.jcc cc delta, 2⟩)
    (nextPC : site.offset + 2#64 = next.offset)
    (takenPC : next.offset + delta = taken.offset) :
    CertifiedReplay s targets replies u [observe u site.instruction] []
      (branchTo u cc (taken.pc s.rip) (next.pc s.rip)) := by
  apply executeSite entry writes site pc live
  have advance := advanceSite s.rip site next _ nextPC
  have jump := advanceSite s.rip next taken _ takenPC
  have executable : canonical (u.rip + 2#64 + delta) = true := by
    rw [pc, advance, jump]
    exact siteCanonical entry taken
  rw [op, step_jcc cc delta live (fun _ => executable), pc, advance, jump]
  rfl

theorem cmpZero (left right : Val) (flags : Flags) :
    (Flags.sub .q left right flags).zf = (left == right) := by
  change (((left - right) &&& BitVec.allOnes 64 &&& BitVec.allOnes 64) == (0 : Val)) = _
  rw [BitVec.and_allOnes, BitVec.and_allOnes]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, show (0 : Val) = 0#64 from rfl, BitVec.zero_add]

def lifecycleSite (life : Lifecycle) : Site :=
  if life == .socketUnknown || life == .startupUnknown then wrap 27 else wrap 10

def afterLifecycle (s : Cpu) (life : Lifecycle) : Cpu :=
  let u := contextArg (aligned s)
  (checkedMem u 16 1 ((wrap 9).pc s.rip)).setRip ((lifecycleSite life).pc s.rip)

def atSite (base : Val) (site : Site) (reads writes : Option (Val × Nat) := none) : Observation :=
  ⟨site.pc base, site.instruction.len, reads, writes, [], none⟩

def publicSpill (base sp : Val) (index : Nat) : Observation :=
  ⟨base + BitVec.ofNat 64 offsets[index]!, if index < 2 then 1 else 2, none,
    some (sp - BitVec.ofNat 64 (8 * (index+1)), 8), [], none⟩

def publicSpills (base sp : Val) : Nat → List Observation
  | 0 => []
  | n+1 => publicSpills base sp n ++ [publicSpill base sp n]

theorem prologuePublic (s : Cpu) (n : Nat) : prologueTrace s n = publicSpills s.rip s.regs.rsp n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change prologueTrace s n ++ [prologueEvent s n] = publicSpills s.rip s.regs.rsp n ++ [publicSpill s.rip s.regs.rsp n]
    rw [ih]
    rfl

def publicEntry (base sp ptr : Val) : List Observation :=
  publicSpills base sp 6 ++ [atSite base (wrap 6), atSite base (wrap 7),
    atSite base (wrap 8) (some (ptr + 16, 8)), atSite base (wrap 9)]

def publicHandle (base ptr : Val) : List Observation :=
  [atSite base (wrap 10) (some (ptr, 8)), atSite base (wrap 11), atSite base (wrap 12)]

theorem selectLifecycle {g : Grants} {targets : ImportTargets} {c : Context} {replies : Replies}
    {s : Cpu} (entry : Entry g targets c s) :
    ∃ trace, CertifiedReplay s targets replies s trace [] (afterLifecycle s c.life) ∧ trace.length = 10 ∧ trace = publicEntry s.rip s.regs.rsp (context s).base := by
  let u := contextArg (aligned s)
  have written := spillsWrites entry 6 (by decide)
  have first := (pushes (replies := replies) entry 6 (by decide)).append (alignStack (replies := replies) entry)
  have moved := executeSite (replies := replies) (u := aligned s) entry written (wrap 7) rfl entry.live
    (show step (wrap 7).instruction (aligned s) = u from context_effect (aligned s) entry.live)
  have uPC : u.rip = (wrap 8).pc s.rip := by
    change s.rip + 14#64 + 3#64 = s.rip + 17#64
    rw [BitVec.add_assoc]
    rfl
  let marked := checkedMem u 16 1 ((wrap 9).pc s.rip)
  have cmp := compareMem (replies := replies) (u := u) entry written (wrap 8) (wrap 9) 16 1 entry.live uPC rfl rfl
  have branch := executeBranch (replies := replies) (u := marked) entry written (wrap 9) (wrap 27) (wrap 10)
    .a 69 entry.live rfl rfl rfl rfl
  have old : u.mem.readSize .q (u.regs.rbx + 16) = c.life.encoding := by
    change (spills s 6).readSize .q ((context s).base + 16) = _
    exact (frameContextWord entry 16 (by decide)).trans entry.contextValue.2
  have marker : Cc.a.eval marked.flags = (c.life == .socketUnknown || c.life == .startupUnknown) := by
    change Cc.a.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbx + 16)) 1 u.flags) = _
    rw [old, lifecycleComparison]
  have target : branchTo marked .a ((wrap 27).pc s.rip) ((wrap 10).pc s.rip) = afterLifecycle s c.life := by
    unfold branchTo
    rw [marker]
    unfold afterLifecycle lifecycleSite
    split <;> rfl
  rw [target] at branch
  refine ⟨_, first.append (moved.append (cmp.append branch)), rfl, ?_⟩
  have branchObs : observe marked (wrap 9).instruction = atSite s.rip (wrap 9) := rfl
  have comparison : observe u (wrap 8).instruction = atSite s.rip (wrap 8) (some ((context s).base + 16, 8)) := by
    change (⟨u.rip, 5, some ((context s).base + 16, 8), none, [], none⟩ : Observation) = _
    rw [uPC]
    rfl
  unfold publicEntry
  change (prologueTrace s 6 ++ [observe (afterPush s 6) (wrap 6).instruction]) ++
    ([observe (aligned s) (wrap 7).instruction] ++
     ([observe u (wrap 8).instruction] ++ [observe marked (wrap 9).instruction])) = _
  rw [prologuePublic, comparison, branchObs]
  rw [List.append_assoc]
  rfl


def handleSite (c : Context) : Site := if c.slot = closed then wrap 17 else wrap 13

def handleLoaded (s : Cpu) (c : Context) : Cpu :=
  let u := afterLifecycle s c.life
  {u with regs := {u.regs with rcx := c.slot}, rip := (wrap 11).pc s.rip}

def handleCompared (s : Cpu) (c : Context) : Cpu :=
  let u := handleLoaded s c
  {u with flags := Flags.sub .q c.slot closed u.flags, rip := (wrap 12).pc s.rip}

def handleSelected (s : Cpu) (c : Context) : Cpu :=
  (handleCompared s c).setRip ((handleSite c).pc s.rip)

theorem initialEncoding {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) : contextEncoded (context s).base (afterLifecycle s c.life) c := by
  change (spills s 6).readSize .q (context s).base = c.slot ∧
    (spills s 6).readSize .q ((context s).base + 16) = c.life.encoding
  have first : (spills s 6).readSize .q (context s).base = s.mem.readSize .q (context s).base := by
    simpa only [BitVec.add_zero] using frameContextWord entry 0 (by decide)
  exact ⟨first.trans entry.contextValue.1, (frameContextWord entry 16 (by decide)).trans entry.contextValue.2⟩

private theorem loadHandleEffect (u : Cpu) (live : u.ms = none) :
    step (wrap 10).instruction u =
      {u with regs := {u.regs with rcx := u.mem.readSize .q u.regs.rbx}, rip := u.rip + 3#64} := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx}), 3⟩ u = _
  rw [step_mov_reg_mem .q .rcx _ live rfl]
  have ea : ({base := some .rbx} : Ea).addr u (u.rip + 3#64) = u.regs.rbx := by
    simp [Ea.addr, Ea.offset, Regs.get, show (0 : Val) = 0#64 from rfl]
  rw [ea]
  rfl

private theorem compareHandleEffect (u : Cpu) (live : u.ms = none) :
    step (wrap 11).instruction u =
      {u with flags := Flags.sub .q u.regs.rcx closed u.flags, rip := u.rip + 4#64} := by
  change step ⟨.bin .cmp .q (.reg .rcx) (.imm closed), 4⟩ u = _
  rw [step_cmp_reg_imm .q .rcx closed live]
  have full (word : Val) : Value.trunc .q word = word := BitVec.and_allOnes
  simp only [Cpu.getReg, Regs.get, full]
  rfl

theorem selectHandle {g : Grants} {targets : ImportTargets} {c : Context} {replies : Replies} {s : Cpu}
    (entry : Entry g targets c s) (resolved : lifecycleSite c.life = wrap 10) :
    ∃ trace, CertifiedReplay s targets replies (afterLifecycle s c.life) trace [] (handleSelected s c) ∧ trace.length = 3 ∧ trace = publicHandle s.rip (context s).base := by
  let u := afterLifecycle s c.life
  let read := handleLoaded s c
  let compared := handleCompared s c
  have writes := spillsWrites entry 6 (by decide)
  have pc : u.rip = (wrap 10).pc s.rip := congrArg (fun site : Site => site.pc s.rip) resolved
  have slot : u.mem.readSize .q u.regs.rbx = c.slot := (initialEncoding entry).1
  have load : step (wrap 10).instruction u = read := by
    have live : u.ms = none := entry.live
    rw [loadHandleEffect u live, slot, pc, advanceSite s.rip (wrap 10) (wrap 11) 3#64 rfl]
    rfl
  have a := executeSite (replies := replies) (u := u) entry writes (wrap 10) pc entry.live load
  have cmp : step (wrap 11).instruction read = compared := by
    have live : read.ms = none := entry.live
    rw [compareHandleEffect read live]
    have loc : read.rip = (wrap 11).pc s.rip := rfl
    rw [loc, advanceSite s.rip (wrap 11) (wrap 12) 4#64 rfl]
    rfl
  have b := executeSite (replies := replies) (u := read) entry writes (wrap 11) rfl entry.live cmp
  have branch := executeBranch (replies := replies) (u := compared) entry writes (wrap 12) (wrap 17) (wrap 13)
    .e 16 entry.live rfl rfl rfl rfl
  have target : branchTo compared .e ((wrap 17).pc s.rip) ((wrap 13).pc s.rip) = handleSelected s c := by
    have equal : Cc.e.eval compared.flags = (c.slot == closed) := cmpZero c.slot closed read.flags
    unfold branchTo handleSelected handleSite
    rw [equal]
    by_cases absent : c.slot = closed
    · simp only [absent, beq_self_eq_true, if_true]
      rfl
    · simp only [if_neg absent, beq_eq_false_iff_ne.mpr absent, Bool.false_eq_true, if_false]
      rfl
  rw [target] at branch
  refine ⟨_, a.append (b.append branch), rfl, ?_⟩
  have readObs : observe u (wrap 10).instruction = atSite s.rip (wrap 10) (some ((context s).base, 8)) := by
    change (⟨u.rip, 3, some ((context s).base, 8), none, [], none⟩ : Observation) = _
    rw [pc]
    rfl
  change [observe u (wrap 10).instruction, observe read (wrap 11).instruction,
    observe compared (wrap 12).instruction] = _
  rw [readObs]
  rfl

end Discv5.ShellClose.X86_64.Windows
