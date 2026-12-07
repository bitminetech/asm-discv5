import Proofs.Discv5IPLANX86_64
import X86.Theorems

namespace Discv5.IPLAN.X86_64
open X86

structure Live (base stop : Val) (s : Cpu) : Prop where
  image : ImageLoaded base s.mem
  running : s.ms = none
  returnOutside : ∀ i : Site, pcAt base i ≠ stop
  executablePC : ∀ i : Site, canonical (pcAt base i) = true
  returnCanonical : canonical stop = true

theorem Live.keep {base stop : Val} {s t : Cpu} (stable : Live base stop s) (same : kept t = kept s) :
    Live base stop t := by
  have memory : (kept t).mem = (kept s).mem := congrArg Cpu.mem same
  have status : (kept t).ms = (kept s).ms := congrArg Cpu.ms same
  change t.mem = s.mem at memory
  exact ⟨memory.symm ▸ stable.image, status.trans stable.running, stable.returnOutside, stable.executablePC,
    stable.returnCanonical⟩

structure Segment (base stop : Val) (s t : Cpu) (trace : List Observation) (sites : List Site) : Prop where
  replay : Replay base stop s trace t
  keep : kept t = kept s
  pcs : trace.map Observation.pc = sites.map (pcAt base)
  events : ∀ event ∈ trace, AtSite base event

theorem Segment.trans {base stop : Val} {s t u : Cpu} {left right : List Observation} {a b : List Site}
    (first : Segment base stop s t left a) (second : Segment base stop t u right b) :
    Segment base stop s u (left ++ right) (a ++ b) :=
  ⟨first.replay.append second.replay, second.keep.trans first.keep,
    by simp only [List.map_append, first.pcs, second.pcs],
    fun event membership => (List.mem_append.mp membership).elim (first.events event) (second.events event)⟩

private theorem observe_read (s : Cpu) (i : Instr) :
    (observe s i).read.isSome = readsData i := by
  unfold observe readsData
  split <;> rfl

theorem onSite {base stop : Val} {s t : Cpu} (i : Site) (live : Live base stop s)
    (atPC : s.rip = pcAt base i) (effect : step (instructionAt i) s = t) (frame : kept t = kept s) :
    Segment base stop s t [observe s (instructionAt i)] [i] := by
  refine ⟨?_, frame, ?_, ?_⟩
  · rw [← effect]
    refine .next live.running (fun eq => live.returnOutside i (atPC.symm.trans eq)) ?_ (.done _)
    simpa [instructionAt, getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)] using
      fetch_site base s i.val i.isLt live.image (by
        simpa [pcAt, getElem!_pos offsets i.val i.isLt] using atPC)
  · have observed : (observe s (instructionAt i)).pc = s.rip := rfl
    exact congrArg List.singleton (observed.trans atPC)
  · intro event member
    have same := List.mem_singleton.mp member
    subst event
    exact ⟨i, atPC, rfl, observe_read s _⟩

theorem low32 (v : Val) : Value.trunc .d v = (v.truncate 32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Value.trunc, BitVec.toNat_and, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
  change v.toNat &&& (2 ^ 32 - 1) = (v.toNat % 2 ^ 32) % 2 ^ 64
  have small := Nat.mod_lt v.toNat (by decide : 0 < 2 ^ 32)
  have within : v.toNat % 2 ^ 32 < 2 ^ 64 := by omega
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt within]

theorem sub_zf_q (a b : Val) (flags : Flags) : (Flags.sub .q a b flags).zf = (a == b) := by
  change (Value.trunc .q (Value.trunc .q (a - b)) == 0#64) = (a == b)
  simp only [Value.trunc, show Size.mask .q = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    exact (by simpa [h] using (BitVec.sub_add_cancel a b).symm)
  · intro h
    simp [h]

private theorem sub_truncate32 (a b : Val) :
    (a - b).truncate 32 = a.truncate 32 - b.truncate 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
  have aBound := a.isLt
  have bBound := b.isLt
  omega

theorem sub_zf_d (a b : Val) (flags : Flags) :
    (Flags.sub .d a b flags).zf = (a.truncate 32 == b.truncate 32) := by
  change (Value.trunc .d (Value.trunc .d (a - b)) == 0#64) = _
  rw [low32, low32 (a - b)]
  have truncate : (((a - b).truncate 32).zeroExtend 64).truncate 32 = (a - b).truncate 32 := by
    simp [BitVec.zeroExtend, BitVec.truncate]
  rw [truncate, sub_truncate32]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    have zero := congrArg (fun v : Val => v.truncate 32) h
    have reduced : a.truncate 32 - b.truncate 32 = 0#32 := by
      simpa [BitVec.zeroExtend, BitVec.truncate] using zero
    exact (by simpa [reduced] using (BitVec.sub_add_cancel (a.truncate 32) (b.truncate 32)).symm)
  · intro h
    simp [h]

def setFlagPC (s : Cpu) (flags : Flags) (pc : Val) : Cpu :=
  {s with flags := flags, rip := pc}

def cmpMid (s : Cpu) (flags : Flags) (bytes : Nat) : Cpu :=
  setFlagPC s flags (s.rip + BitVec.ofNat 64 bytes)

def cmpFinal (s : Cpu) (flags : Flags) (pc : Val) : Cpu := setFlagPC s flags pc

def testZF (want : Bool) := if want then Cc.e else Cc.ne

theorem branchPair {base stop : Val} {s : Cpu} (compare jump taken fall : Site)
    (live : Live base stop s) (pc : s.rip = pcAt base compare)
    (delta : Val) (nextOffset : offsets[compare.val]! + (instructionAt compare).len = offsets[jump.val]!)
    (takenOffset : offsets[jump.val]! + (instructionAt jump).len + delta.toNat = offsets[taken.val]!)
    (fallOffset : offsets[jump.val]! + (instructionAt jump).len = offsets[fall.val]!)
    (want : Bool) (flags : Flags) (df : flags.df = s.flags.df)
    (compareEffect : step (instructionAt compare) s = cmpMid s flags (instructionAt compare).len)
    (jumpInstr : instructionAt jump = ⟨.jcc (testZF want) delta, (instructionAt jump).len⟩) :
    let mid := cmpMid s flags (instructionAt compare).len
    let target := if flags.zf == want then taken else fall
    let finished := cmpFinal s flags (pcAt base target)
    Segment base stop s finished [observe s (instructionAt compare), observe mid (instructionAt jump)] [compare, jump] := by
  let mid := cmpMid s flags (instructionAt compare).len
  let target := if flags.zf == want then taken else fall
  let finished := cmpFinal s flags (pcAt base target)
  have frame : kept mid = kept s := by simp [mid, cmpMid, setFlagPC, kept, df]
  have first := onSite compare live pc compareEffect frame
  have nextPC : mid.rip = pcAt base jump := by
    change s.rip + BitVec.ofNat 64 (instructionAt compare).len = _
    unfold pcAt at pc ⊢
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun n => base + BitVec.ofNat 64 n) nextOffset
  have takenPC : mid.rip + BitVec.ofNat 64 (instructionAt jump).len + delta = pcAt base taken := by
    unfold pcAt at nextPC ⊢
    rw [nextPC]
    have generated : BitVec.ofNat 64 offsets[jump.val]! + BitVec.ofNat 64 (instructionAt jump).len + delta =
        BitVec.ofNat 64 offsets[taken.val]! := by
      rw [← BitVec.ofNat_add, (show delta = BitVec.ofNat 64 delta.toNat by simp), ← BitVec.ofNat_add, takenOffset]
    simpa only [BitVec.add_assoc] using congrArg (fun d => base + d) generated
  have fallPC : mid.rip + BitVec.ofNat 64 (instructionAt jump).len = pcAt base fall := by
    unfold pcAt at nextPC ⊢
    rw [nextPC, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun n => base + BitVec.ofNat 64 n) fallOffset
  have decision : (testZF want).eval mid.flags = (flags.zf == want) := by
    cases want <;> simp [testZF, Cc.eval, mid, cmpMid, setFlagPC]
  have jumpEffect : step (instructionAt jump) mid = finished := by
    have allowed (_ : (testZF want).eval mid.flags = true) :
        canonical (mid.rip + BitVec.ofNat 64 (instructionAt jump).len + delta) := by
      rw [takenPC]
      exact live.executablePC taken
    conv => lhs; rw [jumpInstr]
    rw [step_jcc _ _ (live.keep frame).running allowed, decision, takenPC, fallPC]
    unfold finished target
    split <;> rfl
  have finale : kept finished = kept mid := rfl
  exact first.trans (onSite jump (live.keep frame) nextPC jumpEffect finale)

theorem jumpAt {base stop : Val} {s : Cpu} (i dst : Site) (live : Live base stop s)
    (pc : s.rip = pcAt base i) (instr : instructionAt i = ⟨.jmp (.rel delta), (instructionAt i).len⟩)
    (landing : offsets[i.val]! + (instructionAt i).len + delta.toNat = offsets[dst.val]!) :
    Segment base stop s {s with rip := pcAt base dst} [observe s (instructionAt i)] [i] := by
  have next : s.rip + BitVec.ofNat 64 (instructionAt i).len + delta = pcAt base dst := by
    unfold pcAt at pc ⊢
    rw [pc]
    have generated : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 (instructionAt i).len + delta =
        BitVec.ofNat 64 offsets[dst.val]! := by
      rw [← BitVec.ofNat_add, (show delta = BitVec.ofNat 64 delta.toNat by simp), ← BitVec.ofNat_add, landing]
    simpa only [BitVec.add_assoc] using congrArg (fun d => base + d) generated
  have canonicalTarget : canonical (s.rip + BitVec.ofNat 64 (instructionAt i).len + delta) := by
    rw [next]
    exact live.executablePC dst
  refine onSite (t := {s with rip := pcAt base dst}) i live pc ?_ rfl
  conv => lhs; rw [instr]
  rw [step_jmp_rel _ live.running canonicalTarget, next]

def retState (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := continuation s}

theorem retAt {base stop : Val} {s : Cpu} (i : Site) (live : Live base stop s) (pc : s.rip = pcAt base i)
    (instr : instructionAt i = ⟨.ret, 1⟩) (slot : continuation s = stop) :
    Segment base stop s (retState s) [observe s (instructionAt i)] [i] := by
  refine onSite (t := retState s) i live pc ?_ rfl
  have legal : canonical (s.readMem .q (s.regs.get .rsp)) = true := by
    change canonical (continuation s) = true
    rw [slot]
    exact live.returnCanonical
  rw [instr, step_ret_taken live.running legal]
  rfl

end Discv5.IPLAN.X86_64
