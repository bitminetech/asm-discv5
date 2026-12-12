import ImportedProofs.Discv5SendWhoareyouX86_64.ThroughSend

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Reseed.X86_64 (read_word_congr)

def ThroughSend.nextTick {p : Program} {s current : Cpu} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {challenge : Challenge} (run : ThroughSend p s current scope env tick challenge) : Nat :=
  tick + (scalarEvents Fragment.send.instructions current).length + 1 + (run.send.chunks.map SendPath.Trace.length).sum

structure Returned (s out : Cpu) : Prop where
  live : out.ms = none
  link : out.rip = s.mem.readSize .q s.regs.rsp
  stack : out.regs.rsp = s.regs.rsp + 8#64
  rbx : out.regs.rbx = s.regs.rbx
  rbp : out.regs.rbp = s.regs.rbp
  r12 : out.regs.r12 = s.regs.r12
  r13 : out.regs.r13 = s.regs.r13
  r14 : out.regs.r14 = s.regs.r14
  r15 : out.regs.r15 = s.regs.r15

theorem Entry.leave_stage {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    {env : Environment (p.scope s actual)} {tick : Nat}
    (send : ThroughSend p s current (p.scope s actual) env tick challenge) :
    let pre := send.send.result
    let out := Fragment.leave.run pre
    Returned s out ∧ PlatformEffects pre out ∧ out.mem = pre.mem ∧
    ∀ m, KeepsBorrowed (p.scope s actual) pre.mem.read m.read →
      ∃ finalMem, Scheduled p.base p.words env send.nextTick {pre with mem := m}
        (scalarEvents Fragment.leave.instructions pre) {out with mem := finalMem} ∧
        KeepsBorrowed (p.scope s actual) pre.mem.read finalMem.read := by
  dsimp only
  let pre := send.send.result
  have back : pre.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    apply read_word_congr
    intro i inside
    have valid : (returnRegion s).Valid := entry.stack.upper
    have hit := caller_region_contains_offset (returnRegion s) valid i inside
    exact send.shared _ (.inr (.inr (.inr (.inr (.inr (.inr hit))))))
  obtain ⟨live, mem, ret, sp, bx, bp, r12, r13, r14, r15⟩ :=
    finish send.send.live send.stack send.spills back entry.liveReturn.1
  have pos : pre.rip = p.base + BitVec.ofNat 64 Fragment.leave.sites.head! := send.send.resume
  obtain ⟨_, _, _, schedule⟩ := fragment_schedule (.leave send.stack : Location s .leave pre)
    pos send.send.live entry.stack entry.scratch entry.ownCode entry.relocations send.send.resident.caller
    entry.codeImmutable env send.nextTick
  have platform := Fragment.platform .leave pre send.send.live (by
    intro _
    change canonical (pre.mem.readSize .q (pre.regs.rsp + 56#64)) = true
    rw [show pre.regs.rsp = s.regs.rsp - 56#64 from send.stack, BitVec.sub_add_cancel, back]
    exact entry.liveReturn.1)
  refine ⟨⟨live, ret, sp, bx, bp, r12, r13, r14, r15⟩, platform, mem, ?_⟩
  intro m held
  obtain ⟨finalMem, run, endHeld⟩ := schedule m held
  rw [mem] at endHeld
  exact ⟨finalMem, run, endHeld⟩

end Discv5.SendWhoareyou.X86_64
