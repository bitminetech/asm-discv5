import ImportedProofs.Discv5OnHandshake.X86_64Gates
import ImportedProofs.Discv5OnHandshake.X86_64Args

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative)

def compareAt (s : Cpu) (addr v pc : Address) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q addr) v s.flags, rip := pc}

theorem Cursor.compareAtWord {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (cur : Cursor initial i s) (delta v : Address)
    (op : instructionAt i = ⟨.bin .cmp .q (.mem (relative .r15 delta)) (.imm v),8⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]! + 8#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let addr := s.regs.r15 + delta
    let t := compareAt s addr v (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [readEvent initial.rip i addr 8] t ∧
    Cursor initial j t ∧ t.flags.zf = (s.mem.readSize .q addr == v) := by
  dsimp only
  refine ⟨cur.instruction entry ?_ ?_,⟨rfl,cur.live,cur.image⟩,?_⟩
  · rw [op, step_cmp_mem_imm .q _ v cur.live rfl, relative_addr,cur.pc,site_add _ i j _ edge]
    have mask : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes
    simp [compareAt,Value.trunc,Size.mask,mask,Regs.get]
  · unfold readEvent
    rw [op]
    simp only [observe,NodeAdd.X86_64.observe,relative_addr,cur.pc]
    rfl
  · have mask (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
    simp [compareAt, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero,
      Value.trunc, Size.mask, mask]
    apply Bool.eq_iff_iff.mpr
    simp [BitVec.sub_eq_iff_eq_add]

def absentRecordJump (v : Address) := (v == 0#64)
def absentRecordTarget (v : Address) : Site := if absentRecordJump v then 36 else 20
def absentRecordTrace (base addr : Address) := [readEvent base 18 addr 8, event base 19]
def absentRecordState (base v : Address) (s : Cpu) :=
  compareAt s (s.regs.r15 + 352) 0 (sitePC base (absentRecordTarget v))

theorem absentRecord_run {initial s : Cpu} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 18 s) (arg : s.mem.readSize .q (s.regs.r15 + 352) = v)
    (valid : canonical (sitePC initial.rip 36) = true) :
    Replay initial.rip (continuation initial) s (absentRecordTrace initial.rip (s.regs.r15 + 352))
      (absentRecordState initial.rip v s) ∧
    Cursor initial (absentRecordTarget v) (absentRecordState initial.rip v s) := by
  obtain ⟨a,ct,hz⟩ := cur.compareAtWord (j := 19) entry 352 0 rfl rfl
  rw [arg] at hz
  have test : Cc.e.eval
      (compareAt s (s.regs.r15 + 352) 0 (sitePC initial.rip 19)).flags = absentRecordJump v :=
    hz
  have path := ct.selectAt (yes := 36) (no := 20) entry 2 .e 86 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def badSignatureJump (v : Address) := !(v == 1#64)
def badSignatureTarget (v : Address) : Site := if badSignatureJump v then 90 else 52
def badSignatureTrace (base addr : Address) := [readEvent base 50 addr 8, event base 51]
def badSignatureState (base v : Address) (s : Cpu) :=
  compareAt s (s.regs.r15 + 11016) 1 (sitePC base (badSignatureTarget v))

theorem badSignature_run {initial s : Cpu} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 50 s) (arg : s.mem.readSize .q (s.regs.r15 + 11016) = v)
    (valid : canonical (sitePC initial.rip 90) = true) :
    Replay initial.rip (continuation initial) s (badSignatureTrace initial.rip (s.regs.r15 + 11016))
      (badSignatureState initial.rip v s) ∧
    Cursor initial (badSignatureTarget v) (badSignatureState initial.rip v s) := by
  obtain ⟨a,ct,hz⟩ := cur.compareAtWord (j := 51) entry 11016 1 rfl rfl
  rw [arg] at hz
  have test : Cc.ne.eval
      (compareAt s (s.regs.r15 + 11016) 1 (sitePC initial.rip 51)).flags = badSignatureJump v :=
    congrArg Bool.not hz
  have path := ct.selectAt (yes := 90) (no := 52) entry 6 .ne 187 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

end Discv5.OnHandshake.X86_64
