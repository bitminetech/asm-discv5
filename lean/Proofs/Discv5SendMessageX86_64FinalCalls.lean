import Proofs.Discv5SendMessageX86_64Flag

namespace Discv5.SendMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def keyTrace (base sp : Address) : List Access :=
  [event base 50,event base 51,event base 52,⟨sitePC base 53,5,none,some (sp-8,8)⟩]

def sendKey (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with rdi := s.regs.r14, rsi := s.regs.r15 + 13064, rdx := 16}}
  (t.push .q (sitePC base 54)).setRip (childPC base .random)

theorem send_key {initial s : Cpu} (entry : SaveEntry initial) (c50 : Cursor initial 50 s)
    (valid : canonical (childPC initial.rip .random) = true) :
    Replay initial.rip (continuation initial) s (keyTrace initial.rip s.regs.rsp) (sendKey initial.rip s) := by
  obtain ⟨r50,c51⟩ := c50.moveAt (j := 51) entry .rdi .r14 3 rfl rfl
  obtain ⟨r51,c52⟩ := c51.leaAt (j := 52) entry .rsi .r15 13064 7 rfl rfl
  obtain ⟨r52,c53⟩ := c52.countAt (j := 53) entry 16 rfl rfl rfl
  have r53 := c53.call (j := 54) entry .random (-8887) rfl rfl rfl valid
  have run := r50.append (r51.append (r52.append (r53)))
  simpa only [sendKey,movePC,Regs.get,Regs.set] using run

def encodeTrace (base sp : Address) : List Access :=
  [event base 69,event base 70,⟨sitePC base 71,4,some (sp,8),none⟩,
   ⟨sitePC base 72,5,some (sp+8,8),none⟩,⟨sitePC base 73,5,none,some (sp-8,8)⟩]

def sendEncode (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with
    rdi := s.regs.r13, rsi := s.regs.rbx, rdx := s.mem.readSize .q s.regs.rsp,
    rcx := s.mem.readSize .q (s.regs.rsp+8)}}
  (t.push .q (sitePC base 74)).setRip (childPC base .encode)

theorem send_encode {initial s : Cpu} (entry : SaveEntry initial) (c69 : Cursor initial 69 s)
    (valid : canonical (childPC initial.rip .encode) = true) :
    Replay initial.rip (continuation initial) s (encodeTrace initial.rip s.regs.rsp) (sendEncode initial.rip s) := by
  obtain ⟨r69,c70⟩ := c69.moveAt (j := 70) entry .rdi .r13 3 rfl rfl
  obtain ⟨r70,c71⟩ := c70.moveAt (j := 71) entry .rsi .rbx 3 rfl rfl
  obtain ⟨r71,c72⟩ := c71.loadAt (j := 72) entry .rdx (relative .rsp 0) 4 rfl rfl rfl
  obtain ⟨r72,c73⟩ := c72.loadAt (j := 73) entry .rcx (relative .rsp 8) 5 rfl rfl rfl
  have r73 := c73.call (j := 74) entry .encode (-6044) rfl rfl rfl valid
  have run := r69.append (r70.append (r71.append (r72.append r73)))
  simpa [sendEncode,encodeTrace,movePC,Regs.get,Regs.set,Ea.addr,Ea.offset,relative] using run

end Discv5.SendMessage.X86_64
