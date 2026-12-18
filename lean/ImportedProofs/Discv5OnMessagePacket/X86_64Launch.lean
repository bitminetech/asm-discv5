import ImportedProofs.Discv5OnMessagePacket.X86_64Transfer

namespace Discv5.OnMessagePacket.X86_64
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
  | session => exact session_find_jump entry pc valid
  | decrypt => exact message_decrypt_jump entry pc valid
  | dispatch => exact handle_message_jump entry pc valid
  | probe => exact probe_jump entry pc valid
  | allocate => exact allocate_jump entry pc valid
  | create => exact challenge_new_jump entry pc valid
  | send => exact send_whoareyou_jump entry pc valid

theorem launch_args {base work slot : Address} {s : Cpu} {port : Port}
    (h : InPlace work slot s port) :
    InPlace work slot (launch base port s) port := by
  rcases h with ⟨ctx,args,retained⟩
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · exact ctx.workReg
  · exact ctx.sender
  · exact ctx.endpoint
  · exact args
  · exact retained

theorem invoke {initial s : Cpu} {work slot : Address} (entry : SaveEntry initial) (port : Port)
    (pc : Cursor initial (entrySite port) s)
    (h : Before work slot s port)
    (valid : canonical (childPC initial.rip (targetChild port)) = true) :
    let u := prepare initial.rip s port
    let t := launch initial.rip port u
    Replay initial.rip (continuation initial) s (prepareTrace initial.rip port ++ branchTrace initial.rip s.regs.rsp port) t ∧
    InPlace work slot t port ∧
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

end Discv5.OnMessagePacket.X86_64
