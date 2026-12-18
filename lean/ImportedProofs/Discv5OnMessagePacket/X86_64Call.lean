import ImportedProofs.Discv5OnMessagePacket.X86_64Link
import ImportedProofs.Discv5OnMessagePacket.Align

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView)

structure AtChild (base : Address) (l : Layout) (slot : Address) (port : Port) (t : Cpu) : Prop where
  args : InPlace l.scratch.base slot t port
  pc : t.rip = childPC base (targetChild port)
  link : continuation t = sitePC base (resumeSite port)
  sp : t.regs.rsp = callSP l
  aligned : (callSP l).toNat % 16 = 8
  live : t.ms = none
  forward : t.flags.df = false

def callTrace (base : Address) (l : Layout) (port : Port) :=
  prepareTrace base port ++ branchTrace base (resumeSP l) port

def callState (base : Address) (s : Cpu) (port : Port) :=
  launch base port (prepare base s port)

theorem call_packet {initial s : Cpu} {l : Layout} {d : SendMessage.Input}
    (v : l.Valid d) (arch : l.isa = .x86_64)
    (entry : SaveEntry initial) {slot : Address} {port : Port}
    (pc : Cursor initial (entrySite port) s)
    (sp : s.regs.rsp = resumeSP l)
    (args : Before l.scratch.base slot s port)
    (forward : s.flags.df = false)
    (target : canonical (childPC initial.rip (targetChild port)) = true)
    :
    let t := callState initial.rip s port
    Replay initial.rip (continuation initial) s (callTrace initial.rip l port) t ∧
    AtChild initial.rip l slot port t ∧
    Intact l (byteView s.mem) (byteView t.mem) ∧
    SameBytes (byteView s.mem) (byteView t.mem) (OnMessagePacket.saves l) := by
  obtain ⟨path,placed,head,ptr,write⟩ := invoke entry port pc args target
  have aligned := child_alignment v
  simp only [Layout.linkBytes,PacketEncode.Frame.linkSize,arch] at aligned
  obtain ⟨base,ret,data,saved⟩ := pushed_link v arch sp ptr write
  rw [sp] at path
  refine ⟨path,⟨placed,head,ret,base,aligned,?_,?_⟩,data,saved⟩
  · cases port <;> exact pc.live
  · cases port <;> exact forward

end Discv5.OnMessagePacket.X86_64
