import ImportedProofs.Discv5OnHandshake.X86_64Transfer

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

def launch (base : Address) (port : Port) (s : Cpu) : Cpu :=
  (s.push .q (sitePC base (resumeSite port))).setRip (childPC base (targetChild port))

def branchTrace (base sp : Address) (port : Port) : List Access :=
  [⟨sitePC base (jumpSite port),5,none,some (sp-8,8)⟩]

theorem launched {initial s : Cpu} (entry : SaveEntry initial) (port : Port)
    (pc : Cursor initial (jumpSite port) s)
    (valid : canonical (childPC initial.rip (targetChild port)) = true) :
    Replay initial.rip (continuation initial) s (branchTrace initial.rip s.regs.rsp port)
      (launch initial.rip port s) := by
  cases port with
  | probe => exact challenge_find_jump entry pc valid
  | decode => exact enr_decode_jump entry pc valid
  | equal => exact equal_jump entry pc valid
  | node => exact node_find_jump entry pc valid
  | verify => exact id_verify_jump entry pc valid
  | sender => exact first_copy_jump entry pc valid
  | recipient => exact second_copy_jump entry pc valid
  | derive => exact derive_keys_jump entry pc valid
  | openMessage => exact message_decrypt_jump entry pc valid
  | put => exact session_put_jump entry pc valid
  | add => exact node_add_jump entry pc valid
  | dispatch => exact handle_message_jump entry pc valid

theorem launch_args {base : Address} {q : Pointers} {s : Cpu} {port : Port}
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

theorem invoke {initial s : Cpu} {q : Pointers} (entry : SaveEntry initial) (port : Port)
    (pc : Cursor initial (entrySite port) s)
    (h : Before q s port)
    (valid : canonical (childPC initial.rip (targetChild port)) = true) :
    let u := prepare initial.rip s port
    let t := launch initial.rip port u
    Replay initial.rip (continuation initial) s (prepareTrace initial.rip port ++ branchTrace initial.rip s.regs.rsp port) t ∧
    InPlace q t port ∧
    t.rip = childPC initial.rip (targetChild port) ∧
    t.regs.rsp = s.regs.rsp - 8 ∧
    t.mem = (s.push .q (sitePC initial.rip (resumeSite port))).mem := by
  obtain ⟨args,jump,memory,stable,placed⟩ := preparation entry port pc h
  have transfer := launched entry port jump valid
  rw [stable] at transfer
  refine ⟨args.append transfer,launch_args placed,rfl,?_,?_⟩
  · change (prepare initial.rip s port).regs.rsp - 8 = _
    rw [stable]
  · simp only [launch,Cpu.setRip,Cpu.push,Cpu.setReg,Cpu.writeMem,Regs.get,memory,stable]

end Discv5.OnHandshake.X86_64
