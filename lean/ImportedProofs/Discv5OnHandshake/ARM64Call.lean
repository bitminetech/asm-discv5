import ImportedProofs.Discv5OnHandshake.ARM64Launch
import ImportedProofs.Discv5OnMessagePacket.Align

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (callSP resumeSP Intact child_alignment resume_call saves_inside)
open PacketEncode (SameBytes)

structure AtChild (base : Address) (l : Layout) (q : Pointers) (port : Port) (t : State) : Prop where
  args : InPlace q t port
  pc : t.pc = childPC base (targetChild port)
  link : t.readReg64 .lr = sitePC base (resumeSite port)
  sp : t.sp = callSP l
  aligned : (callSP l).toNat % 16 = 0
  live : t.status = .Running

def callTrace (base : Address) (port : Port) :=
  prepareTrace base port ++ branchTrace base port

def callState (base : Address) (s : State) (port : Port) :=
  launch base port (prepare base s port)

theorem call_handshake {initial s : State} {l : Layout} {d : SendMessage.Input}
    (v : l.Valid d) (arch : l.isa = .arm64)
    (entry : SaveEntry initial) {q : Pointers} {port : Port}
    (pc : Cursor initial (entrySite port) s)
    (sp : s.sp = resumeSP l)
    (args : Before q s port)
    :
    let t := callState initial.pc s port
    Replay initial.pc (continuation initial) s (callTrace initial.pc port) t ∧
    AtChild initial.pc l q port t ∧
    Intact l s.mem t.mem ∧
    SameBytes s.mem t.mem (OnMessagePacket.saves l) := by
  obtain ⟨path,placed,head,ret,mem,ptr⟩ := invoke entry port pc args
  have aligned := child_alignment v
  simp only [Layout.linkBytes,PacketEncode.Frame.linkSize,arch] at aligned
  have eq := (resume_call (l := l) (by rw [arch]; decide)).1
  refine ⟨path,⟨placed,head,ret,ptr.trans (sp.trans eq),aligned,?_⟩,?_,?_⟩
  · cases port <;> exact pc.live
  · exact fun q _ => congrArg (fun m : Memory => m.read8 q) mem
  · exact ⟨(saves_inside v).1,fun q _ => congrArg (fun m : Memory => m.read8 q) mem⟩

end Discv5.OnHandshake.ARM64
