import Proofs.Discv5ShellOpenX86_64MacOSSystem

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside read_word_unchanged)

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

variable [host : Host] {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt} {op : Operation}

def indexWord (op : Operation) := BitVec.ofNat 64 (route .pinned op).index
def helperDelta (op : Operation) := common .pinned - ((route .pinned op).helper + 10)

def indexed (s t : Cpu) (op : Operation) : Cpu :=
  {t with regs := {t.regs with rsp := s.regs.rsp - 216}
          mem := t.mem.writeSize .q (s.regs.rsp - 216) (indexWord op)
          rip := t.rip + 5}

def commonStart (s t : Cpu) (op : Operation) : Cpu :=
  (indexed s t op).setRip (resolverCode s.rip)

omit host in
theorem indexEffect (t : Cpu) (op : Operation) (live : t.ms = none) :
    step ⟨.push .q (.imm (indexWord op)),5⟩ t = (t.push .q (indexWord op)).setRip (t.rip+5) := by
  simp [step, Cpu.stopped, live, Cpu.readOperand, Value.trunc, Size.mask]
  rw [show 18446744073709551615#64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]

omit host in
theorem relEffect (t : Cpu) (delta dest : Val) (live : t.ms = none)
    (target : t.rip + 5 + delta = dest) (checked : canonical dest = true) :
    step ⟨.jmp (.rel delta),5⟩ t = t.setRip dest := by
  simp [step, Cpu.stopped, live]
  change t.setRipChecked (t.rip + 5 + delta) = _
  rw [target]
  simp [Cpu.setRipChecked, Cpu.setRip, checked, live]

theorem helperRun (e : Entry g ep s) (fr : Frame s t) (op : Operation)
    (live : t.ms = none) (pc : t.rip = helper s.rip op) (stack : t.regs.rsp = s.regs.rsp - 208) :
    LoaderRun (continuation s) [5,5] t
      [.loader ⟨helper s.rip op,5,none,some (s.regs.rsp-216,8)⟩,
       .loader ⟨helper s.rip op+5,5,none,none⟩] (commonStart s t op) := by
  have size : (route .pinned op).helperCode.length = 10 := by cases op <;> decide +kernel
  have enc : decode (((route .pinned op).helperCode.drop 0).take 5) =
      some ⟨.push .q (.imm (indexWord op)),5⟩ := by cases op <;> decide +kernel
  have enc' : decode (((route .pinned op).helperCode.drop 5).take 5) =
      some ⟨.jmp (.rel (helperDelta op)),5⟩ := by cases op <;> decide +kernel
  have pushed : t.regs.rsp - 8 = s.regs.rsp - 216 := by rw [stack,BitVec.sub_sub]; rfl
  have push : step ⟨.push .q (.imm (indexWord op)),5⟩ t = indexed s t op := by
    rw [indexEffect t op live]
    change ({t with
      regs := {t.regs with rsp := t.regs.rsp - 8},
      mem := t.mem.writeSize .q (t.regs.rsp - 8) (indexWord op), rip := t.rip + 5} : Cpu) = _
    rw [pushed]; rfl
  have after : Frame s (indexed s t op) := SystemFrame.frame (indexStore e t.mem (indexWord op)) fr
  have atJump : (indexed s t op).rip = helper s.rip op + 5 := congrArg (· + 5) pc
  have target : (indexed s t op).rip + 5 + helperDelta op = resolverCode s.rip := by
    rw [atJump, BitVec.add_assoc _ 5 5]
    exact reach _ _ _ 10
  have checked := (e.codeGrant _ (loaderBase e (resolverMember s) (by change 0 < 15; decide))).2
  have first := loaderStep e fr (helperMember s op) (e.helperLoaded op) 0 _ size
    (by change 0 + 5 ≤ 10; decide) (by change 0 < 5; decide) enc (by simpa [helperText] using pc) live push
  have last := loaderStep e after (helperMember s op) (e.helperLoaded op) 5 _ size
    (by change 5 + 5 ≤ 10; decide) (by change 0 < 5; decide) enc' atJump live
    (relEffect _ _ _ live target checked)
  have run := first.append last
  change LoaderRun _ [5,5] t [.loader ⟨t.rip,5,none,some (t.regs.rsp-8,8)⟩,
    .loader ⟨(indexed s t op).rip,5,none,none⟩] _ at run
  rw [pc,pushed,atJump] at run
  exact run

end Discv5.ShellOpen.X86_64.MacOS
