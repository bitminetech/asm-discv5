import ImportedProofs.Discv5OnHandshake.ARM64Enter
import ImportedProofs.Discv5OnHandshake.Selection

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

variable {l : Layout} {d : SendMessage.Input} {q : Pointers} {v : Word} {initial s : State}

structure Positioned (initial : State) (l : Layout) (q : Pointers)
    (site : Site) (s : State) : Prop where
  cursor : Cursor initial site s
  sp : s.sp = resumeSP l
  ctx : Context q s

theorem Resume.position {port : Port} (h : Resume initial.pc l q port s)
    (image : ImageLoaded initial.pc s.mem) :
    Positioned initial l q (resumeSite port) s :=
  ⟨⟨h.pc,h.live,image⟩,h.sp,h.ctx⟩

theorem Positioned.miss (h : Positioned initial l q (resumeSite .probe) s)
    (entry : SaveEntry initial) (arg : s.readReg64 (.gpr 0) = v) :
    let t := missState initial.pc v s
    Replay initial.pc (continuation initial) s (missTrace initial.pc) t ∧
    Positioned initial l q (missTarget v) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := miss_run entry h.cursor arg
  exact ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

theorem Positioned.decodeFailed (h : Positioned initial l q (resumeSite .decode) s)
    (entry : SaveEntry initial) (arg : s.readReg64 (.gpr 0) = v) :
    let t := decodeFailedState initial.pc v s
    Replay initial.pc (continuation initial) s (decodeFailedTrace initial.pc) t ∧
    Positioned initial l q (decodeFailedTarget v) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := decodeFailed_run entry h.cursor arg
  exact ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

theorem Positioned.idMismatch (h : Positioned initial l q (resumeSite .equal) s)
    (entry : SaveEntry initial) (arg : s.readReg64 (.gpr 0) = v) :
    let t := idMismatchState initial.pc v s
    Replay initial.pc (continuation initial) s (idMismatchTrace initial.pc) t ∧
    Positioned initial l q (idMismatchTarget v) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := idMismatch_run entry h.cursor arg
  exact ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

theorem Positioned.noPeer (h : Positioned initial l q (resumeSite .node) s)
    (entry : SaveEntry initial) (arg : s.readReg64 (.gpr 0) = v) :
    let t := noPeerState initial.pc v s
    Replay initial.pc (continuation initial) s (noPeerTrace initial.pc) t ∧
    Positioned initial l q (noPeerTarget v) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := noPeer_run entry h.cursor arg
  exact ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

theorem Positioned.badIdentity (h : Positioned initial l q (resumeSite .verify) s)
    (entry : SaveEntry initial) (arg : s.readReg64 (.gpr 0) = v) :
    let t := badIdentityState initial.pc v s
    Replay initial.pc (continuation initial) s (badIdentityTrace initial.pc) t ∧
    Positioned initial l q (badIdentityTarget v) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := badIdentity_run entry h.cursor arg
  exact ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

theorem Positioned.badKey (h : Positioned initial l q (resumeSite .derive) s)
    (entry : SaveEntry initial) (arg : s.readReg64 (.gpr 0) = v) :
    let t := badKeyState initial.pc v s
    Replay initial.pc (continuation initial) s (badKeyTrace initial.pc) t ∧
    Positioned initial l q (badKeyTarget v) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := badKey_run entry h.cursor arg
  exact ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

theorem Positioned.badTag (h : Positioned initial l q (resumeSite .openMessage) s)
    (entry : SaveEntry initial) (arg : s.readReg64 (.gpr 0) = v) :
    let t := badTagState initial.pc v s
    Replay initial.pc (continuation initial) s (badTagTrace initial.pc) t ∧
    Positioned initial l q (badTagTarget v) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := badTag_run entry h.cursor arg
  exact ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

theorem Positioned.cached (h : Positioned initial l q 91 s)
    (entry : SaveEntry initial) (arg : s.readReg64 (.gpr 23) = v) :
    let t := cachedState initial.pc v s
    Replay initial.pc (continuation initial) s (cachedTrace initial.pc) t ∧
    Positioned initial l q (cachedTarget v) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := cached_run entry h.cursor arg
  exact ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

end Discv5.OnHandshake.ARM64
