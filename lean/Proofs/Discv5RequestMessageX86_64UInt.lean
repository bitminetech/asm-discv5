import Proofs.Discv5RequestMessageX86_64Store
import Proofs.Discv5RequestMessageX86_64Canonical
import Proofs.Discv5RLPUIntEthLib

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress offset_in read_word_unchanged)
open MsgFinish.X86_64 (child_stack child_memory child_link child_rsp_back)

set_option maxRecDepth 14000

abbrev uintBytes := RLPUInt.ethlibReference

def uintAuthority (auth : Authority) : RLPUInt.X86_64.Authority :=
  ⟨auth.readable, auth.writable, auth.executable⟩

def uintChild (base : Address) (j : Site) (u : Cpu) : Cpu :=
  enterChild u (uintTarget base) (sitePC base j)

def adaptUInt (e : RLPUInt.X86_64.Access) : Access :=
  ⟨e.ip, e.width, e.read.map (fun p => (p, 8)), e.write.map (fun w => (w.1, 1))⟩

theorem uint_resume_outside {auth : Authority} {s : Cpu} (entry : Entry auth s) (j : Site) :
    ¬(uintCode s).Contains (sitePC s.rip j) := by
  intro hit
  have high := hit.2
  change (sitePC s.rip j).toNat < (uintTarget s.rip).toNat + 86 at high
  have left : s.rip.toNat ≤ (sitePC s.rip j).toNat := (site_inside entry j).1
  rw [uint_nat entry] at high
  have := entry.calleesBelow
  omega

theorem temp_extent {auth : Authority} {s : Cpu} (entry : Entry auth s) (off width : Nat) (range : off + width ≤ 37) :
    (source s + BitVec.ofNat 64 off).toNat + width < 2^64 := by
  have outer := entry.scratchValid
  change (scratch s).toNat + 11016 + 37 < 2^64 at outer
  rw [BitVec.toNat_add, source_nat entry, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem temp_extent_sub {auth : Authority} {s : Cpu} (entry : Entry auth s) (off width : Nat)
    (range : off + width ≤ 37) {p : Address} (inside : (Region.mk (source s + BitVec.ofNat 64 off) width).Contains p) :
    (temporary s).Contains p := by
  have outer := entry.scratchValid
  change (scratch s).toNat + 11016 + 37 < 2^64 at outer
  change (source s + BitVec.ofNat 64 off).toNat ≤ p.toNat ∧
    p.toNat < (source s + BitVec.ofNat 64 off).toNat + width at inside
  change (source s).toNat ≤ p.toNat ∧ p.toNat < (source s).toNat + 37
  rw [source_nat entry]
  rw [BitVec.toNat_add, source_nat entry, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at inside
  omega

theorem uint_entry {auth : Authority} {s u : Cpu} {i : Site} (entry : Entry auth s)
    (cursor : Cursor s i u) (sp : u.regs.rsp = spillAddress s 7) (j : Site) (off : Nat) (scalar : Address)
    (range : off + (uintBytes scalar).length ≤ 37) (dst : u.regs.rdi = source s + BitVec.ofNat 64 off)
    (data : u.regs.rsi = scalar) : RLPUInt.X86_64.Entry (uintAuthority auth) (uintChild s.rip j u) := by
  let child := uintChild s.rip j u
  have stackEq : child.regs.rsp = spillAddress s 8 := child_stack sp
  have link : RLPUInt.X86_64.continuation child = sitePC s.rip j := child_link sp
  have out : RLPUInt.X86_64.output child = ⟨source s + BitVec.ofNat 64 off, (uintBytes scalar).length⟩ := by
    change Region.mk u.regs.rdi (RLPUInt.reference u.regs.rsi).length = _
    rw [dst, data, ← RLPUInt.ethlibReference_eq]
  have ret : RLPUInt.X86_64.returnSlot child = ⟨spillAddress s 8, 8⟩ := by
    change Region.mk child.regs.rsp 8 = _
    rw [stackEq]
  have inputFrame := child_frame (target := uintTarget s.rip) (resume := sitePC s.rip j) entry cursor.frame sp
  refine {
    live := cursor.live
    loaded := inputFrame.outside.uint entry
    codeExtent := uint_valid entry
    outputExtent := ?_
    pointerNoWrap := ?_
    stackExtent := ret.symm ▸ child_stack_valid entry
    codeSeparate := ?_
    stackSeparate := ?_
    stackAligned := stackEq.symm ▸ child_stack_aligned entry
    directionClear := ?_
    returnStackCanonical := ?_
    nonzeroTarget := base_canonical entry (r := uintCode s) (by simp [code]) (uint_valid entry) 13 (show 13 < 86 by decide)
    longTarget := base_canonical entry (r := uintCode s) (by simp [code]) (uint_valid entry) 30 (show 30 < 86 by decide)
    loopTarget := base_canonical entry (r := uintCode s) (by simp [code]) (uint_valid entry) 62 (show 62 < 86 by decide)
    returnTarget := link.symm ▸ site_canonical entry j
    codeExecutable := entry.codeExecutable (uintCode s) (by simp [code])
    outputWritable := ?_
    stackReadable := ?_
    returnOutside := link.symm ▸ uint_resume_outside entry j
    returnExecutable := link.symm ▸ entry.codeExecutable (callerCode s) (by simp [code]) _ (site_inside entry j) }
  · rw [out]
    exact Nat.le_of_lt (temp_extent entry off _ range)
  · rw [out]
    exact temp_extent entry off _ range
  · rw [out]
    intro p text output
    exact entry.stableLoans (uintCode s) (by simp [code]) (temporary s) (by simp [writeRegions])
      p text (temp_extent_sub entry off _ range output)
  · rw [out, ret]
    intro p linkSlot output
    exact entry.temporarySeparate (stack s) (by simp) p (MsgFinish.X86_64.nested_inside linkSlot)
      (temp_extent_sub entry off _ range output)
  · exact (congrArg (fun cpu : Cpu => cpu.flags.df) cursor.stable).trans entry.directionClear
  · rw [stackEq, child_rsp_back]
    exact entry.stackCanonical 56 (by decide)
  · rw [out]
    exact fun p found => entry.writable (temporary s) (by simp [writeRegions]) p (temp_extent_sub entry off _ range found)
  · rw [ret]
    exact fun p found => entry.stackReadable p (.inl (MsgFinish.X86_64.nested_inside found))

private theorem observe_uint (s : Cpu) (i : Instr) (member : i ∈ RLPUInt.X86_64.instructions) :
    MsgFinish.X86_64.observe s i = adaptUInt (RLPUInt.X86_64.observe i s) := by
  simp only [RLPUInt.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem uint_obs_ip (s : Cpu) (i : Instr) : (RLPUInt.X86_64.observe i s).ip = s.rip := by
  unfold RLPUInt.X86_64.observe
  split <;> rfl

theorem inline_uint {auth : Authority} {initial s t : Cpu} {trace : List RLPUInt.X86_64.Access}
    (entry : Entry auth initial) (run : RLPUInt.X86_64.Retires (uintTarget initial.rip) s trace t)
    (inside : ∀ ev ∈ trace, (uintCode initial).Contains ev.ip) :
    Replay initial.rip (continuation initial) s (trace.map adaptUInt) t := by
  induction run with
  | done => exact .done _
  | @next before after final tail i live fetched member retired _ _ _ ih =>
    have pc : (uintCode initial).Contains before.rip :=
      uint_obs_ip before i ▸ inside (RLPUInt.X86_64.observe i before) List.mem_cons_self
    have next := ih (fun ev h => inside ev (List.mem_cons_of_mem _ h))
    have observed : observeAt initial.rip before i = MsgFinish.X86_64.observe before i :=
      if_neg (MsgFinish.X86_64.offset_outside entry.callerCodeValid (uint_outside entry pc))
    rw [List.map_cons, ← observe_uint before i member, ← observed]
    exact .next live (fun eq => entry.returnOutside (uintCode initial) (by simp [code]) (eq ▸ pc))
      ((uint_fetch entry pc).trans fetched) (retired.symm ▸ next)

def scalarTrace (base stack ptr data : Address) : List RLPUInt.X86_64.Access :=
  let synthetic : Cpu := { rip := base, regs := {rsp := stack, rdi := ptr, rsi := data} }
  RLPUInt.X86_64.callTrace synthetic

theorem scalar_trace_eq (s : Cpu) (base stack ptr data : Address)
    (ip : s.rip = base) (sp : s.regs.rsp = stack) (dst : s.regs.rdi = ptr) (src : s.regs.rsi = data) :
    RLPUInt.X86_64.callTrace s = scalarTrace base stack ptr data := by
  unfold RLPUInt.X86_64.callTrace scalarTrace
  rw [ip, sp, dst, src]
  rfl

theorem call_uint {auth : Authority} {s u : Cpu} {i j : Site} (callee : CheckedUInt)
    (entry : Entry auth s) (cursor : Cursor s i u) (sp : u.regs.rsp = spillAddress s 7)
    (delta : Address) (inst : instructionAt i = ⟨.call (.rel delta), 5⟩)
    (jump : sitePC s.rip i + 5#64 + delta = uintTarget s.rip)
    (resume : sitePC s.rip i + 5#64 = sitePC s.rip j)
    (off : Nat) (value : Address) (range : off + (uintBytes value).length ≤ 37)
    (dst : u.regs.rdi = source s + BitVec.ofNat 64 off) (data : u.regs.rsi = value) :
    ∃ (t : Cpu) (trace : List RLPUInt.X86_64.Access), Replay s.rip (continuation s) u (callEvent s i :: trace.map adaptUInt) t ∧
      Cursor s j t ∧ t.regs.rsp = spillAddress s 7 ∧
      t.mem = StoreBE.X86_64.writeBytes (u.mem.writeSize .q (spillAddress s 8) (sitePC s.rip j))
        (source s + BitVec.ofNat 64 off) (uintBytes value) ∧
      t.regs.rax = source s + BitVec.ofNat 64 (off + (uintBytes value).length) ∧
      RLPUInt.X86_64.keptRegs t.regs = RLPUInt.X86_64.keptRegs u.regs ∧ trace.length ≤ 69 ∧
      trace = scalarTrace (uintTarget s.rip) (spillAddress s 8) (source s + BitVec.ofNat 64 off) value ∧
      TraceGranted auth s (callEvent s i :: trace.map adaptUInt) := by
  let child := uintChild s.rip j u
  let auth' := uintAuthority auth
  have accepted := uint_entry entry cursor sp j off value range dst data
  obtain ⟨t, trace, completed, bound, _⟩ := callee.termination auth' child accepted
  have grants := (callee.memorySafety auth' child t trace accepted completed).1
  have abi := callee.abi auth' child t trace accepted completed
  have ref := callee.reference auth' child t trace accepted completed
  have input : child.regs.rsi = value := data
  have addr : (RLPUInt.X86_64.output child).base = source s + BitVec.ofNat 64 off := dst
  dsimp only at ref
  rw [input, addr, BitVec.add_assoc, ← BitVec.ofNat_add] at ref
  have decoded (ev : RLPUInt.X86_64.Access) (seen : ev ∈ trace) : (uintCode s).Contains ev.ip := by
    have hit := ((grants ev seen).2.1 0 (grants ev seen).1).1
    simpa only [BitVec.add_zero] using hit
  have atStart : canonical (uintTarget s.rip) = true := by
    have covered := base_canonical entry (r := uintCode s) (by simp [code]) (uint_valid entry) 0
      (show 0 < 86 by decide)
    simpa only [BitVec.add_zero] using covered
  have first := direct_call entry cursor sp (uintTarget s.rip) delta inst jump resume atStart
  have rest := inline_uint entry completed.1 decoded
  have returned : t.rip = sitePC s.rip j := abi.1.trans (child_link sp)
  have childSP : child.regs.rsp = spillAddress s 8 := child_stack sp
  have finalSP : t.regs.rsp = spillAddress s 7 := by
    rw [abi.2.1, childSP, child_rsp_back]
  have protecting := abi.2.2.2
  have kept : RLPUInt.X86_64.keptRegs t.regs = RLPUInt.X86_64.keptRegs u.regs :=
    (congrArg Cpu.regs protecting).symm
  have env : ambient t = ambient u := (congrArg ambient protecting).symm
  have childFrame := child_frame (target := uintTarget s.rip) (resume := sitePC s.rip j) entry cursor.frame sp
  have out : RLPUInt.X86_64.output child = ⟨source s + BitVec.ofNat 64 off, (uintBytes value).length⟩ := by
    change Region.mk u.regs.rdi (RLPUInt.reference u.regs.rsi).length = _
    rw [dst, data, ← RLPUInt.ethlibReference_eq]
  have allowed : TraceGranted auth s (callEvent s i :: trace.map adaptUInt) := by
    have len : (instructionAt i).len = 5 := by rw [inst]
    apply grants_cons (grant_call entry i len)
    intro e selected
    obtain ⟨ev, hit, rfl⟩ := List.mem_map.mp selected
    have permit := grants ev hit
    refine ⟨permit.1, ?_, ?_, ?_⟩
    · intro k hk
      obtain ⟨point, x⟩ := permit.2.1 k hk
      exact ⟨⟨uintCode s, by simp [code], point⟩, x⟩
    · intro p n read k hk
      cases source : ev.read with
      | none => simp [adaptUInt, source] at read
      | some slot =>
        have pair : (slot, 8) = (p, n) :=
          Option.some.inj (by simpa only [adaptUInt, source, Option.map_some] using read)
        injection pair with addrEq widthEq
        subst p
        subst n
        obtain ⟨start, grant⟩ := permit.2.2.1 slot source
        have inside : (stack s).Contains (slot + BitVec.ofNat 64 k) := by
          rw [start, childSP]
          exact slot_inside entry (by decide : 0 < 8) (by decide : 8 ≤ 8) hk
        exact ⟨.inr (.inl inside), (grant k hk).2⟩
    · intro p n written k hk
      cases addr : ev.write with
      | none => simp [adaptUInt, addr] at written
      | some byte =>
        have pair : (byte.1, 1) = (p, n) :=
          Option.some.inj (by simpa only [adaptUInt, addr, Option.map_some] using written)
        injection pair with pointerEqual lengthEqual
        subst p
        subst n
        have zero : k = 0 := by omega
        subst k
        simp only [BitVec.add_zero]
        obtain ⟨hitOut, canWrite⟩ := permit.2.2.2 byte.1 byte.2 addr
        rw [out] at hitOut
        exact ⟨⟨temporary s, by simp [writeRegions], temp_extent_sub entry off _ range hitOut⟩, canWrite⟩
  have exactTrace := (uint_canonical callee accepted completed).trans
    (scalar_trace_eq child _ _ _ _ rfl childSP dst data)
  have frame : StackFrame s t.mem := by
    have stable (p : Address) (no : ¬(temporary s).Contains p) : t.mem.read p = child.mem.read p := by
      apply (callee.memorySafety auth' child t trace accepted completed).2
      rw [out]
      exact fun hit => no (temp_extent_sub entry off _ range hit)
    refine ⟨fun p outside => (stable p (fun hit => outside ⟨temporary s, by simp [writeRegions], hit⟩)).trans
      (childFrame.outside p outside), ?_⟩
    intro n hn
    rw [← childFrame.saved n hn]
    apply read_word_unchanged
    intro k hk
    apply stable
    exact entry.temporarySeparate (stack s) (by simp) _ (slot_inside entry (by omega) (by omega) hk)
  refine ⟨t, trace, first.append rest, ⟨returned, abi.2.2.1, frame, env.trans cursor.stable⟩, finalSP,
    ?_, ref.2, kept, bound, exactTrace, allowed⟩
  have childMemory : child.mem = u.mem.writeSize .q (spillAddress s 8) (sitePC s.rip j) := child_memory sp
  rw [ref.1, childMemory]

end Discv5.RequestMessage.X86_64
