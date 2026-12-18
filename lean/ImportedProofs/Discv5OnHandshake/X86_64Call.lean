import ImportedProofs.Discv5OnHandshake.X86_64Launch
import ImportedProofs.Discv5OnMessagePacket.X86_64Link
import ImportedProofs.Discv5OnMessagePacket.Align

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (callSP resumeSP Intact child_alignment resume_call saves_inside)
open OnMessagePacket.X86_64 (pushed_link)
open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView)

structure AtChild (base : Address) (l : Layout) (q : Pointers) (port : Port) (t : Cpu) : Prop where
  args : InPlace q t port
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

theorem call_handshake {initial s : Cpu} {l : Layout} {d : SendMessage.Input}
    (v : l.Valid d) (arch : l.isa = .x86_64)
    (entry : SaveEntry initial) {q : Pointers} {port : Port}
    (pc : Cursor initial (entrySite port) s)
    (sp : s.regs.rsp = resumeSP l)
    (args : Before q s port)
    (forward : s.flags.df = false)
    (target : canonical (childPC initial.rip (targetChild port)) = true)
    :
    let t := callState initial.rip s port
    Replay initial.rip (continuation initial) s (callTrace initial.rip l port) t ∧
    AtChild initial.rip l q port t ∧
    Intact l (byteView s.mem) (byteView t.mem) ∧
    SameBytes (byteView s.mem) (byteView t.mem) (OnMessagePacket.saves l) := by
  obtain ⟨path,placed,head,ptr,write⟩ := invoke entry port pc args target
  have aligned := child_alignment v
  simp only [Layout.linkBytes,PacketEncode.Frame.linkSize,arch] at aligned
  obtain ⟨base,ret,data,saved⟩ := pushed_link v arch sp ptr write
  rw [sp] at path
  refine ⟨path,⟨placed,head,ret,base,aligned,?_,?_⟩,data,saved⟩
  all_goals
    cases port <;>
      simp [callState,launch,prepare,Cpu.setRip,Cpu.push,Cpu.setReg,Cpu.writeMem,
        probeArgsState,decodeArgsState,equalArgsState,nodeArgsState,verifyArgsState,
        senderArgsState,recipientArgsState,deriveArgsState,openArgsState,putArgsState,
        addArgsState,dispatchArgsState,movePC,ChallengeFind.X86_64.zeroRegister,
        Flags.logic,Flags.fromResult,pc.live,forward]

end Discv5.OnHandshake.X86_64
