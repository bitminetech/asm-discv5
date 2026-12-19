import ImportedProofs.Discv5OnHandshake.X86_64Enter
import ImportedProofs.Discv5OnHandshake.Selection

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

variable {l : Layout} {d : SendMessage.Input} {q : Pointers} {v : Word} {initial s : Cpu}

structure Positioned (initial : Cpu) (l : Layout) (q : Pointers)
    (site : Site) (s : Cpu) : Prop where
  cursor : Cursor initial site s
  sp : s.regs.rsp = resumeSP l
  ctx : Context q s

theorem Resume.position {port : Port} (h : Resume initial.rip l q port s)
    (image : ImageLoaded initial.rip s.mem) :
    Positioned initial l q (resumeSite port) s :=
  ⟨⟨h.pc,h.live,image⟩,h.sp,h.ctx⟩

theorem Positioned.miss (h : Positioned initial l q (resumeSite .probe) s)
    (entry : SaveEntry initial) (arg : s.regs.rax = v)
    (valid : canonical (sitePC initial.rip 90) = true) :
    let t := missState initial.rip v s
    Replay initial.rip (continuation initial) s (missTrace initial.rip) t ∧
    Positioned initial l q (missTarget v) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := miss_run entry h.cursor arg valid
  exact ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

theorem Positioned.decodeFailed (h : Positioned initial l q (resumeSite .decode) s)
    (entry : SaveEntry initial) (arg : s.regs.rax = v)
    (valid : canonical (sitePC initial.rip 90) = true) :
    let t := decodeFailedState initial.rip v s
    Replay initial.rip (continuation initial) s (decodeFailedTrace initial.rip) t ∧
    Positioned initial l q (decodeFailedTarget v) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := decodeFailed_run entry h.cursor arg valid
  exact ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

theorem Positioned.idMismatch (h : Positioned initial l q (resumeSite .equal) s)
    (entry : SaveEntry initial) (arg : s.regs.rax = v)
    (valid : canonical (sitePC initial.rip 90) = true) :
    let t := idMismatchState initial.rip v s
    Replay initial.rip (continuation initial) s (idMismatchTrace initial.rip) t ∧
    Positioned initial l q (idMismatchTarget v) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := idMismatch_run entry h.cursor arg valid
  exact ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

theorem Positioned.noPeer (h : Positioned initial l q (resumeSite .node) s)
    (entry : SaveEntry initial) (arg : s.regs.rax = v)
    (valid : canonical (sitePC initial.rip 90) = true) :
    let t := noPeerState initial.rip v s
    Replay initial.rip (continuation initial) s (noPeerTrace initial.rip) t ∧
    Positioned initial l q (noPeerTarget v) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := noPeer_run entry h.cursor arg valid
  exact ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

theorem Positioned.badIdentity (h : Positioned initial l q (resumeSite .verify) s)
    (entry : SaveEntry initial) (arg : s.regs.rax = v)
    (valid : canonical (sitePC initial.rip 90) = true) :
    let t := badIdentityState initial.rip v s
    Replay initial.rip (continuation initial) s (badIdentityTrace initial.rip) t ∧
    Positioned initial l q (badIdentityTarget v) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := badIdentity_run entry h.cursor arg valid
  exact ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

theorem Positioned.badKey (h : Positioned initial l q (resumeSite .derive) s)
    (entry : SaveEntry initial) (arg : s.regs.rax = v)
    (valid : canonical (sitePC initial.rip 90) = true) :
    let t := badKeyState initial.rip v s
    Replay initial.rip (continuation initial) s (badKeyTrace initial.rip) t ∧
    Positioned initial l q (badKeyTarget v) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := badKey_run entry h.cursor arg valid
  exact ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

theorem Positioned.badTag (h : Positioned initial l q (resumeSite .openMessage) s)
    (entry : SaveEntry initial) (arg : s.regs.rax = v)
    (valid : canonical (sitePC initial.rip 90) = true) :
    let t := badTagState initial.rip v s
    Replay initial.rip (continuation initial) s (badTagTrace initial.rip) t ∧
    Positioned initial l q (badTagTarget v) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := badTag_run entry h.cursor arg valid
  exact ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

theorem Positioned.cached (h : Positioned initial l q 82 s)
    (entry : SaveEntry initial) (arg : s.regs.r14 = v)
    (valid : canonical (sitePC initial.rip 88) = true) :
    let t := cachedState initial.rip v s
    Replay initial.rip (continuation initial) s (cachedTrace initial.rip) t ∧
    Positioned initial l q (cachedTarget v) t ∧ t.mem = s.mem := by
  obtain ⟨path,last⟩ := cached_run entry h.cursor arg valid
  exact ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

end Discv5.OnHandshake.X86_64
