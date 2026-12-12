import ImportedProofs.Discv5SendWhoareyouX86_64.PublicSend
import ImportedProofs.Discv5SendWhoareyouX86_64.NativeTransport

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64

set_option maxRecDepth 8192

private theorem call_public (branch : Callee) (p : Program) {s t : Cpu}
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) :
    CallEvent branch p.base p.copy p.ctr p.send s = CallEvent branch p.base p.copy p.ctr p.send t := by
  change s.regs.get .rsp = t.regs.get .rsp at sp
  simp only [CallEvent, pc, sp]

private theorem local_register_public {s t l r : Cpu} (pub : PublicArguments s t)
    (left : SavedArguments s l) (right : SavedArguments t r) :
    l.regs.rsp = r.regs.rsp ∧ l.regs.r15 = r.regs.r15 :=
  ⟨left.sp.trans (pub.stack ▸ right.sp.symm), left.ctx.trans (pub.context.trans right.ctx.symm)⟩

theorem ThroughMask.publicView_eq {p : Program} {a b : Authority} {actual : Nat} {s t : Cpu}
    {c d : Challenge} (le : Entry p a actual s c) (re : Entry p b actual t d)
    (links : LinkedTexts p) (pub : PublicArguments s t)
    {env : Environment (p.scope s actual)} {env' : Environment (p.scope t actual)} {tick tick' : Nat}
    (l : ThroughMask p s (p.scope s actual) env tick c) (r : ThroughMask p t (p.scope t actual) env' tick' d) :
    l.publicView = r.publicView := by
  have start := le.pc.trans re.pc.symm
  have first := Fragment.events_public .header s t le.running re.running start pub.stack
    (fun _ => pub.context) (by intro h; contradiction)
  have hl := (header_call s le.running p.copy).1
  have hr := (header_call t re.running p.copy).1
  have hargs := local_register_public pub hl hr
  have prep := call_public .copyHeader p
    ((header_arguments s le.running).2.1.trans ((congrArg (· + 94#64) start).trans (header_arguments t re.running).2.1.symm)) hargs.1
  have copy := l.header.copied.public_events r.header.copied pub (header_call s le.running p.copy).2
    (header_call t re.running p.copy).2
  have maskPC := l.header.copied.resume.trans r.header.copied.resume.symm
  have maskSP := l.header.copied.stack.trans (hargs.1.trans r.header.copied.stack.symm)
  have setup := Fragment.events_public .mask _ _ l.header.copied.live r.header.copied.live maskPC maskSP
    (by intro h; contradiction) (by intro h; contradiction)
  have ml := mask_arguments l.header.copied.result l.header.copied.live
  have mr := mask_arguments r.header.copied.result r.header.copied.live
  have maskCall := call_public .ctr p (ml.2.1.trans ((congrArg (· + 13#64) maskPC).trans mr.2.1.symm))
    (ml.2.2.2.1.trans (maskSP.trans mr.2.2.2.1.symm))
  have masked := l.public_events le re (links.valid .mask) r pub
  simp only [ThroughMask.publicView, first, prep, copy, setup, maskCall, masked]

theorem Execution.publicView_eq {p : Program} {a b : Authority} {actual : Nat} {s t u v : Cpu}
    {c d : Challenge} (le : Entry p a actual s c) (re : Entry p b actual t d)
    (links : LinkedTexts p) (pub : SamePublic s t)
    {env : Environment (p.scope s actual)} {env' : Environment (p.scope t actual)}
    (l : Execution p s u (p.scope s actual) env c) (r : Execution p t v (p.scope t actual) env' d) :
    l.publicView = r.publicView := by
  have h := l.mask.publicView_eq le re links pub.toPublicArguments r.mask
  have ivPC := l.mask.ret.trans r.mask.ret.symm
  have ivArgs := local_register_public pub.toPublicArguments l.mask.saved r.mask.saved
  have iv := Fragment.events_public .iv _ _ l.mask.live r.mask.live ivPC ivArgs.1
    (by intro eq; contradiction) (fun _ => ivArgs.2)
  have il := iv_arguments l.mask.result l.mask.live
  have ir := iv_arguments r.mask.result r.mask.live
  have callIV := call_public .copyIV p (il.2.1.trans ((congrArg (· + 44#64) ivPC).trans ir.2.1.symm))
    (il.2.2.1.trans (ivArgs.1.trans ir.2.2.1.symm))
  have copyIV := l.packet.iv.copy.public_events r.packet.iv.copy pub.toPublicArguments
    l.packet.iv.layout r.packet.iv.layout
  have maskedPC := l.packet.iv.copy.resume.trans r.packet.iv.copy.resume.symm
  have maskedArgs := local_register_public pub.toPublicArguments l.packet.iv.saved r.packet.iv.saved
  have masked := Fragment.events_public .masked _ _ l.packet.iv.copy.live r.packet.iv.copy.live
    maskedPC maskedArgs.1 (by intro eq; contradiction) (by intro eq; contradiction)
  have ml := masked_arguments l.packet.iv.copy.result l.packet.iv.copy.live
  have mr := masked_arguments r.packet.iv.copy.result r.packet.iv.copy.live
  have callMasked := call_public .copyMasked p
    (ml.2.1.trans ((congrArg (· + 13#64) maskedPC).trans mr.2.1.symm))
    (ml.2.2.2.1.trans (maskedArgs.1.trans mr.2.2.2.1.symm))
  have copyMasked := l.packet.masked.copy.public_events r.packet.masked.copy pub.toPublicArguments
    l.packet.masked.layout r.packet.masked.layout
  have sendPC := l.packet.masked.copy.resume.trans r.packet.masked.copy.resume.symm
  have sendArgs := local_register_public pub.toPublicArguments l.packet.masked.saved r.packet.masked.saved
  have send := Fragment.events_public .send _ _ l.packet.masked.copy.live r.packet.masked.copy.live
    sendPC sendArgs.1 (by intro eq; contradiction) (by intro eq; contradiction)
  have sl := send_arguments l.packet.masked.copy.result l.packet.masked.copy.live
  have sr := send_arguments r.packet.masked.copy.result r.packet.masked.copy.live
  have callSend := call_public .sendPacket p (sl.2.1.trans ((congrArg (· + 7#64) sendPC).trans sr.2.1.symm))
    (sl.2.2.2.1.trans (sendArgs.1.trans sr.2.2.2.1.symm))
  have sent := l.send.public_chunks le re pub r.send
  have leave := Fragment.events_public .leave _ _ l.send.send.live r.send.send.live
    (l.send.send.resume.trans r.send.send.resume.symm)
    (l.send.stack.trans (pub.stack ▸ r.send.stack.symm)) (by intro eq; contradiction) (by intro eq; contradiction)
  simp only [Execution.publicView, h, iv, callIV, copyIV, masked, callMasked, copyMasked, send, callSend, sent, leave]

theorem Entry.public_trace {p : Program} {a b : Authority} {actual : Nat} {s t u v : Cpu}
    {c d : Challenge} (le : Entry p a actual s c) (re : Entry p b actual t d)
    (links : LinkedTexts p) (pub : SamePublic s t)
    {env : Environment (p.scope s actual)} {env' : Environment (p.scope t actual)} {xs ys : List NativeEvent}
    (left : Complete p env s u xs) (right : Complete p env' t v ys) :
    xs.map NativeEvent.publicView = ys.map NativeEvent.publicView := by
  obtain ⟨lf, ⟨l⟩, lab, _, _⟩ := le.execute env
  obtain ⟨rf, ⟨r⟩, rab, _, _⟩ := re.execute env'
  obtain ⟨levents, lp, _, lr⟩ := l.native le links
  obtain ⟨revents, rp, _, rr⟩ := r.native re links
  obtain ⟨rfl, rfl⟩ := left.1.unique links lr left.2 lab.link
  obtain ⟨rfl, rfl⟩ := right.1.unique links rr right.2 rab.link
  exact lp.trans ((l.publicView_eq le re links pub r).trans rp.symm)

end Discv5.SendWhoareyou.X86_64
