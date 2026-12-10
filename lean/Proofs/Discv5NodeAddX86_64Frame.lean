import Proofs.Discv5NodeAddX86_64Prologue
import X86.Theorems

set_option maxRecDepth 4000

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline

def frameState (s : Cpu) : Cpu :=
  let p := afterPush s 6
  (((p.setFlags (Flags.sub .q (p.regs.get .rsp) 40 p.flags)).setReg .q .rsp
    (p.regs.get .rsp - 40)).setRip (p.rip + 4#64))

theorem frame_step {g : Grants} {s : Cpu} (entry : Entry g s enr) :
    Replay s.rip (continuation s) (afterPush s 6)
      [observe (afterPush s 6) (instructionAt ⟨6, by decide⟩)] (frameState s) := by
  let i : Site := ⟨6, by decide⟩
  have live : (afterPush s 6).ms = none := entry.running
  have currentPC : (afterPush s 6).rip = sitePC s.rip i := rfl
  have inside : (afterPush s 6).rip ≠ continuation s := by
    intro eq
    have member : callerCode s ∈ codeRegions s := by simp [codeRegions]
    have pos : (callerCode s).Contains (sitePC s.rip i) := by
      have within : ∀ off ∈ offsets, off < Image.x86_64.length := by decide +kernel
      unfold sitePC
      rw [getElem!_pos offsets i.val (show i.val < offsets.length from i.isLt)]
      exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (within _ (List.getElem_mem i.isLt))
    exact entry.returnOutside _ member ((currentPC.symm.trans eq) ▸ pos)
  have fetched := linked_fetch_site s.rip (afterPush s 6) i (afterPush_image entry 6 (by omega)) currentPC
  apply Replay.next live inside fetched
  change Replay s.rip (continuation s)
    (step ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ (afterPush s 6)) [] (frameState s)
  rw [Discv5.Bucket.X86_64.immediate_sub _ _ _ _ live]
  exact .done _

theorem native_frame {g : Grants} {s : Cpu} (entry : Entry g s enr) :
    Replay s.rip (continuation s) s
      (prologueTrace s 6 ++ [observe (afterPush s 6) (instructionAt ⟨6, by decide⟩)])
      (frameState s) := (pushes entry 6 (by omega)).append (frame_step entry)

structure Cursor (initial : Cpu) (i : Site) (s : Cpu) : Prop where
  pc : s.rip = sitePC initial.rip i
  live : s.ms = none
  image : ImageLoaded initial.rip s.mem

def movePC (s : Cpu) (dst : GPR) (value pc : Address) : Cpu :=
  {s with regs := s.regs.set dst value, rip := pc}

def event (base : Address) (i : Site) : Access :=
  ⟨sitePC base i, (instructionAt i).len, none, none⟩

theorem site_add (base : Address) (i j : Site) (n : Address)
    (next : BitVec.ofNat 64 offsets[i.val]! + n = BitVec.ofNat 64 offsets[j.val]!) :
    sitePC base i + n = sitePC base j := by
  simpa only [sitePC, BitVec.add_assoc] using congrArg (base + ·) next

theorem Cursor.moveAt {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial enr)
    (start : Cursor initial i s) (dst src : GPR) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.reg src), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := movePC s dst (s.regs.get src) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  let t := movePC s dst (s.regs.get src) (sitePC initial.rip j)
  have inside : s.rip ≠ continuation initial := by
    intro eq
    have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
    have pos : (callerCode initial).Contains (sitePC initial.rip i) := by
      have within : ∀ off ∈ offsets, off < Image.x86_64.length := by decide +kernel
      unfold sitePC
      rw [getElem!_pos offsets i.val (show i.val < offsets.length from i.isLt)]
      exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (within _ (List.getElem_mem i.isLt))
    exact entry.returnOutside _ member ((start.pc.symm.trans eq) ▸ pos)
  have effect : step (instructionAt i) s = t := by
    rw [op, step_mov_reg_reg .q dst src start.live, start.pc, site_add _ i j _ next]
    simp [t, movePC, Value.writeView_q, Cpu.getReg]
  have observation : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc
  constructor
  · have fetched := linked_fetch_site initial.rip s i start.image start.pc
    have replay := Replay.next start.live inside fetched (.done (step (instructionAt i) s))
    rw [effect, observation] at replay
    exact replay
  · exact ⟨rfl, start.live, start.image⟩

theorem frame_cursor {g : Grants} {s : Cpu} (entry : Entry g s enr) :
    Cursor s ⟨7, by decide⟩ (frameState s) := by
  constructor
  · change (afterPush s 6).rip + 4#64 = _
    simp [afterPush, sitePC, offsets, BitVec.add_assoc]
  · exact entry.running
  · exact afterPush_image entry 6 (by omega)

def setup1 (s : Cpu) := movePC (frameState s) .r15 (frameState s).regs.rdi (sitePC s.rip ⟨8, by decide⟩)
def setup2 (s : Cpu) := movePC (setup1 s) .rbx (setup1 s).regs.rsi (sitePC s.rip ⟨9, by decide⟩)
def setup3 (s : Cpu) := movePC (setup2 s) .rbp (setup2 s).regs.rdx (sitePC s.rip ⟨10, by decide⟩)
def setup4 (s : Cpu) := movePC (setup3 s) .rdi (setup3 s).regs.rbx (sitePC s.rip ⟨11, by decide⟩)
def setup5 (s : Cpu) := movePC (setup4 s) .rsi (setup4 s).regs.rsp (sitePC s.rip ⟨12, by decide⟩)

theorem native_setup {g : Grants} {s : Cpu} (entry : Entry g s enr) :
    Replay s.rip (continuation s) (frameState s)
      [event s.rip ⟨7, by decide⟩, event s.rip ⟨8, by decide⟩,
       event s.rip ⟨9, by decide⟩, event s.rip ⟨10, by decide⟩,
       event s.rip ⟨11, by decide⟩] (setup5 s) ∧
    Cursor s ⟨12, by decide⟩ (setup5 s) := by
  have ⟨a, ac⟩ := (frame_cursor entry).moveAt (j := ⟨8, by decide⟩) entry .r15 .rdi 3 (by decide +kernel) (by decide +kernel)
  have ⟨b, bc⟩ := ac.moveAt (j := ⟨9, by decide⟩) entry .rbx .rsi 3 (by decide +kernel) (by decide +kernel)
  have ⟨c, cc⟩ := bc.moveAt (j := ⟨10, by decide⟩) entry .rbp .rdx 3 (by decide +kernel) (by decide +kernel)
  have ⟨d, dc⟩ := cc.moveAt (j := ⟨11, by decide⟩) entry .rdi .rbx 3 (by decide +kernel) (by decide +kernel)
  have ⟨e, ec⟩ := dc.moveAt (j := ⟨12, by decide⟩) entry .rsi .rsp 3 (by decide +kernel) (by decide +kernel)
  exact ⟨((((a.append b).append c).append d).append e), ec⟩

theorem setup_registers (s : Cpu) :
    (setup5 s).regs.r15 = s.regs.rdi ∧
    (setup5 s).regs.rbx = s.regs.rsi ∧
    (setup5 s).regs.rbp = s.regs.rdx ∧
    (setup5 s).regs.rdi = s.regs.rsi ∧
    (setup5 s).regs.rsi = s.regs.rsp - 88#64 ∧
    (setup5 s).regs.rsp = s.regs.rsp - 88#64 := by
  simp [setup5, setup4, setup3, setup2, setup1, movePC, frameState, afterPush,
    spillAddress, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.set, Regs.get,
    Value.writeView_q, BitVec.sub_sub, BitVec.add_assoc]

def endpointCallState (s : Cpu) : Cpu :=
  ((setup5 s).push .q (sitePC s.rip ⟨13, by decide⟩)).setRip (childPC s.rip .endpoint)

theorem endpoint_target (base : Val) :
    sitePC base ⟨12, by decide⟩ + 5#64 + (-1874 : Val) = childPC base .endpoint := by
  simp [sitePC, offsets, childPC, childOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem native_endpoint_call {g : Grants} {s : Cpu} (entry : Entry g s enr) :
    Replay s.rip (continuation s) (setup5 s)
      [observe (setup5 s) (instructionAt ⟨12, by decide⟩)] (endpointCallState s) := by
  let i : Site := ⟨12, by decide⟩
  have start := (native_setup entry).2
  have codeMember : childCode s .endpoint ∈ codeRegions s := by simp [codeRegions]
  have position : (childCode s .endpoint).Contains (childPC s.rip .endpoint) := by
    have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ codeMember)
      (show 0 < childExtent .endpoint by decide +kernel)
    simpa [childCode] using pos
  have targetCanonical : canonical (childPC s.rip .endpoint) = true :=
    (entry.codeGrant _ codeMember _ position).2
  have inside : (setup5 s).rip ≠ continuation s := by
    intro eq
    have member : callerCode s ∈ codeRegions s := by simp [codeRegions]
    have pos : (callerCode s).Contains (sitePC s.rip i) := by
      have within : ∀ off ∈ offsets, off < Image.x86_64.length := by decide +kernel
      unfold sitePC
      rw [getElem!_pos offsets i.val (show i.val < offsets.length from i.isLt)]
      exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (within _ (List.getElem_mem i.isLt))
    exact entry.returnOutside _ member ((start.pc.symm.trans eq) ▸ pos)
  have fetched := linked_fetch_site s.rip (setup5 s) i start.image start.pc
  apply Replay.next start.live inside fetched
  change Replay s.rip (continuation s)
    (step ⟨.call (.rel (-1874)), 5⟩ (setup5 s)) [] (endpointCallState s)
  have can : canonical ((setup5 s).rip + 5#64 + (-1874 : Val)) = true := by
    rw [start.pc, endpoint_target]
    exact targetCanonical
  rw [Discv5.Bucket.X86_64.call_effect _ _ start.live can, start.pc, endpoint_target]
  have next : sitePC s.rip ⟨12, by decide⟩ + 5#64 = sitePC s.rip ⟨13, by decide⟩ := by
    apply site_add
    decide +kernel
  rw [next]
  exact .done _

theorem endpoint_call_registers (s : Cpu) :
    (endpointCallState s).regs.rdi = s.regs.rsi ∧
    (endpointCallState s).regs.rsi = s.regs.rsp - 88#64 ∧
    (endpointCallState s).regs.rsp = s.regs.rsp - 96#64 ∧
    (endpointCallState s).rip = childPC s.rip .endpoint := by
  simp [endpointCallState, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.set, Regs.get,
    Value.writeView_q, setup_registers, BitVec.sub_sub]

theorem endpoint_call_return (s : Cpu) :
    Discv5.ENREndpoint.X86_64.continuation (endpointCallState s) = sitePC s.rip ⟨13, by decide⟩ := by
  unfold Discv5.ENREndpoint.X86_64.continuation endpointCallState
  change (((setup5 s).mem.writeSize .q ((setup5 s).regs.rsp - 8#64)
    (sitePC s.rip ⟨13, by decide⟩)).readSize .q ((setup5 s).regs.rsp - 8#64)) = _
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

end Discv5.NodeAdd.X86_64
