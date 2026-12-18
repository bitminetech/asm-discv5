import Proofs.Discv5ShellOpenX86_64MacOSHelper

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside read_word_unchanged)

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable [host : Host] {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt} {op : Operation}

def cookieDelta := cookie .pinned - (common .pinned + 7)
def binderDelta := binder .pinned - (common .pinned + 15)
def cookieInstruction : Instr := ⟨.lea .q .r11 {ripRel := true, disp := cookieDelta},7⟩

def withCookie (s t : Cpu) : Cpu :=
  {t with regs := {t.regs with r11 := key s.rip}, rip := t.rip + 7}

def pushed (s t : Cpu) : Cpu :=
  {withCookie s t with
    regs := {(withCookie s t).regs with rsp := s.regs.rsp - 224}
    mem := t.mem.writeSize .q (s.regs.rsp - 224) (key s.rip)
    rip := t.rip + 9}

omit host in
theorem cookieEffect (live : t.ms = none) (pc : t.rip = resolverCode s.rip) :
    step cookieInstruction t = withCookie s t := by
  unfold cookieInstruction
  rw [step_lea (s := t) (len := 7) .q .r11 _ live rfl]
  have addr : t.rip + 7#64 + cookieDelta = key s.rip := by
    rw [pc]; exact reach _ _ _ _
  simp [withCookie, Value.writeView, Regs.set, Ea.offset, addr]

omit host in
theorem pushCookie (live : t.ms = none) (stack : t.regs.rsp = s.regs.rsp - 216) :
    step ⟨.push .q (.reg .r11),2⟩ (withCookie s t) = pushed s t := by
  have running : (withCookie s t).ms = none := by simp only [withCookie,live]
  rw [Discv5.Bucket.X86_64.push_effect (withCookie s t) .r11 2 running]
  simp [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem, Regs.get, Regs.set,
    Value.writeView, Size.bytes, withCookie, pushed, stack, BitVec.sub_sub, BitVec.add_assoc]

theorem binderValue (e : Entry g ep s) (fr : Frame s t) :
    t.mem.readSize .q (resolverSlot s.rip) = host.resolver := by
  rw [← e.binderTarget]
  apply read_word_unchanged
  intro j hj
  exact fr _ (e.binderApart _ (offset_in (e.loaderValid _ (by simp)) hj))

theorem binderRun (e : Entry g ep s) (fr : Frame s t) (live : t.ms = none)
    (pc : t.rip = resolverCode s.rip) (stack : t.regs.rsp = s.regs.rsp - 216) :
    LoaderRun (continuation s) [7,2,6] t
      [.loader ⟨resolverCode s.rip,7,none,none⟩,
       .loader ⟨resolverCode s.rip+7,2,none,some (s.regs.rsp-224,8)⟩,
       .loader ⟨resolverCode s.rip+9,6,some (resolverSlot s.rip,8),none⟩]
      ((pushed s t).setRip host.resolver) := by
  let a := withCookie s t
  let b := pushed s t
  have ready : Frame s a := by intro p h; simp only [a, withCookie]; exact fr p h
  have final : Frame s b := by
    intro a h
    simp only [b, pushed]
    exact (cookieStore e t.mem (key s.rip) _ (fun hit => h (sysWrite hit))).trans (fr _ h)
  have size : (commonCode .pinned).length = 15 := by decide
  have pa : a.rip = resolverCode s.rip + 7 := congrArg (· + 7) pc
  have pb : b.rip = resolverCode s.rip + 9 := congrArg (· + 9) pc
  have addr : b.rip + 6 + binderDelta = resolverSlot s.rip := by
    rw [pb, BitVec.add_assoc _ 9 6]
    exact reach _ _ _ 15
  have data : b.mem.readSize .q (b.rip + 6 + binderDelta) = host.resolver := by
    rw [addr]
    exact binderValue e final
  have first := loaderStep e fr (resolverMember s) e.commonLoaded 0 cookieInstruction size
    (by change 0 + 7 ≤ 15; decide) (by decide) (by decide +kernel)
    (by simpa [resolverText] using pc) live (cookieEffect live pc)
  have aLive : a.ms = none := by simp only [a,withCookie,live]
  have bLive : b.ms = none := by simp only [b,pushed,withCookie,live]
  have second := loaderStep e ready (resolverMember s) e.commonLoaded 7 ⟨.push .q (.reg .r11),2⟩ size
    (by change 7 + 2 ≤ 15; decide) (by decide) (by decide +kernel) pa aLive (pushCookie live stack)
  have last := loaderStep e final (resolverMember s) e.commonLoaded 9 (ripJump binderDelta) size
    (by change 9 + 6 ≤ 15; decide) (by decide) (by decide +kernel) pb bLive
    (Discv5.ShellClose.X86_64.MacOS.ripJump_effect b _ _ bLive data (e.targets _ (.inl rfl)).1)
  have obs : loaderAccess b (ripJump binderDelta) = ⟨b.rip,6,some (resolverSlot s.rip,8),none⟩ := by
    simp only [ripJump, loaderAccess, Ea.addr, Ea.offset]
    change Access.mk _ _ (some (b.rip + 6 + binderDelta,8)) _ = _
    rw [addr]
  have run := (first.append second).append last
  rw [obs] at run
  change LoaderRun _ [7,2,6] t [.loader ⟨t.rip,7,none,none⟩,
    .loader ⟨a.rip,2,none,some (a.regs.rsp-8,8)⟩, .loader ⟨b.rip,6,some (resolverSlot s.rip,8),none⟩] _ at run
  have aStack : a.regs.rsp = s.regs.rsp - 216 := by simp only [a,withCookie, stack]
  rw [pc,pa,pb,aStack,BitVec.sub_sub] at run
  exact run

end Discv5.ShellOpen.X86_64.MacOS
