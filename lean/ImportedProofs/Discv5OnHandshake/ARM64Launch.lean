import ImportedProofs.Discv5OnHandshake.ARM64Transfer

namespace Discv5.OnHandshake.ARM64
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
  | probe => exact challenge_find_jump entry pc
  | decode => exact enr_decode_jump entry pc
  | equal => exact equal_jump entry pc
  | node => exact node_find_jump entry pc
  | verify => exact id_verify_jump entry pc
  | sender => exact first_copy_jump entry pc
  | recipient => exact second_copy_jump entry pc
  | derive => exact derive_keys_jump entry pc
  | openMessage => exact message_decrypt_jump entry pc
  | put => exact session_put_jump entry pc
  | add => exact node_add_jump entry pc
  | dispatch => exact handle_message_jump entry pc

theorem launch_args {base : Address} {q : Pointers} {s : State} {port : Port}
    (h : InPlace q s port) :
    InPlace q (launch base port s) port := by
  rcases h with ⟨ctx,args⟩
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩
  · exact ctx.work
  · exact ctx.state
  · exact ctx.slot
  · exact ctx.key
  · exact ctx.flag
  · exact ctx.sender
  · exact args

theorem invoke {initial s : State} {q : Pointers} (entry : SaveEntry initial) (port : Port)
    (pc : Cursor initial (entrySite port) s)
    (h : Before q s port) :
    let u := prepare initial.pc s port
    let t := launch initial.pc port u
    Replay initial.pc (continuation initial) s (prepareTrace initial.pc port ++ branchTrace initial.pc port) t ∧
    InPlace q t port ∧
    t.pc = childPC initial.pc (targetChild port) ∧
    t.readReg64 .lr = sitePC initial.pc (resumeSite port) ∧
    t.mem = s.mem ∧ t.sp = s.sp := by
  obtain ⟨args,jump,memory,stable,placed⟩ := preparation entry port pc h
  exact ⟨args.append (launched entry port jump),launch_args placed,rfl,rfl,memory,stable⟩

end Discv5.OnHandshake.ARM64
