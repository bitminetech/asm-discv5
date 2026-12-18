import ImportedProofs.Discv5OnMessagePacket.ARM64Transfer

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

def launch (base : Address) (port : Port) (s : State) : State :=
  (s.writeReg64 .lr (sitePC base (resumeSite port))).setPC (childPC base (targetChild port))

def branchTrace (base : Address) (port : Port) : List Access :=
  [mark base (jumpSite port)]

theorem launched {initial s : State} (entry : SaveEntry initial) (port : Port)
    (pc : Cursor initial (jumpSite port) s) :
    Replay initial.pc (continuation initial) s (branchTrace initial.pc port)
      (launch initial.pc port s) := by
  cases port with
  | session => exact session_find_jump entry pc
  | decrypt => exact message_decrypt_jump entry pc
  | dispatch => exact handle_message_jump entry pc
  | probe => exact probe_jump entry pc
  | allocate => exact allocate_jump entry pc
  | create => exact challenge_new_jump entry pc
  | send => exact send_whoareyou_jump entry pc

theorem launch_args {base work slot : Address} {s : State} {port : Port}
    (h : InPlace work slot s port) :
    InPlace work slot (launch base port s) port := by
  rcases h with ⟨ctx,args,retained⟩
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · exact ctx.workReg
  · exact ctx.sender
  · exact ctx.endpoint
  · exact args
  · exact retained

theorem invoke {initial s : State} {work slot : Address} (entry : SaveEntry initial) (port : Port)
    (pc : Cursor initial (entrySite port) s)
    (h : Before work slot s port) :
    let u := prepare initial.pc s port
    let t := launch initial.pc port u
    Replay initial.pc (continuation initial) s (prepareTrace initial.pc port ++ branchTrace initial.pc port) t ∧
    InPlace work slot t port ∧
    t.pc = childPC initial.pc (targetChild port) ∧
    t.readReg64 .lr = sitePC initial.pc (resumeSite port) ∧
    t.mem = s.mem ∧ t.sp = s.sp := by
  obtain ⟨args,jump,memory,stable,placed⟩ := preparation entry port pc h
  exact ⟨args.append (launched entry port jump),launch_args placed,rfl,rfl,memory,stable⟩

end Discv5.OnMessagePacket.ARM64
