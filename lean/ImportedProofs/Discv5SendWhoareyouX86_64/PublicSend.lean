import ImportedProofs.Discv5SendWhoareyouX86_64.PublicStages
import ImportedProofs.Discv5SendWhoareyouX86_64.ThroughSend

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64

structure SamePublic (s t : Cpu) : Prop extends PublicArguments s t where
  buffer : Discv5.Action.X86_64.buffer s = Discv5.Action.X86_64.buffer t
  used : Discv5.Action.X86_64.used s = Discv5.Action.X86_64.used t
  returnPC : s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp

private def publicGrants : Discv5.SendPacket.X86_64.Grants :=
  ⟨fun _ => True, fun _ => True, fun _ => True⟩

private theorem comparison_entry {g : Discv5.SendPacket.X86_64.Grants} {actual : Nat} {s : Cpu}
    (entry : Discv5.SendPacket.X86_64.Entry g actual s) :
    Discv5.SendPacket.X86_64.Entry publicGrants actual s := by
  exact { entry with
    returnExec := trivial
    codeGrant := fun r member x inside => ⟨trivial, (entry.codeGrant r member x inside).2⟩
    stackGrant := fun x inside => ⟨trivial, trivial, (entry.stackGrant x inside).2.2⟩
    readGrant := fun r member x inside => ⟨trivial, (entry.readGrant r member x inside).2⟩
    actionGrant := fun x inside => ⟨trivial, trivial, (entry.actionGrant x inside).2.2⟩ }

theorem ThroughSend.public_chunks {p : Program} {a b : Authority} {actual : Nat} {s t ls rs : Cpu}
    {c d : Challenge} (left : Entry p a actual s c) (right : Entry p b actual t d) (same : SamePublic s t)
    {env : Environment (p.scope s actual)} {env' : Environment (p.scope t actual)} {tick tick' : Nat}
    (l : ThroughSend p s ls (p.scope s actual) env tick c)
    (r : ThroughSend p t rs (p.scope t actual) env' tick' d) :
    l.send.chunks = r.send.chunks := by
  let x := called (Fragment.send.run ls) p.send
  let y := called (Fragment.send.run rs) p.send
  have xcap : Discv5.Action.X86_64.capacity x = actual :=
    (congrArg Discv5.Baseline.Region.size l.queue).trans left.queue.capacity
  have ycap : Discv5.Action.X86_64.capacity y = actual :=
    (congrArg Discv5.Baseline.Region.size r.queue).trans right.queue.capacity
  have xb : Discv5.Action.X86_64.buffer x = Discv5.Action.X86_64.buffer s :=
    congrArg Discv5.Baseline.Region.base l.queue
  have yb : Discv5.Action.X86_64.buffer y = Discv5.Action.X86_64.buffer t :=
    congrArg Discv5.Baseline.Region.base r.queue
  have ctx : x.regs.rdi = y.regs.rdi := l.layout.context.trans (same.context.trans r.layout.context.symm)
  have pub : Discv5.SendPacket.X86_64.SamePublic x y := by
    refine ⟨rfl, l.layout.stack.trans (same.stack ▸ r.layout.stack.symm),
      l.send.continuation.trans r.send.continuation.symm,
      l.layout.endpoint.trans (same.challenge ▸ r.layout.endpoint.symm),
      l.layout.length.trans r.layout.length.symm, ?_, ?_, xb.trans (same.buffer.trans yb.symm),
      xcap.trans ycap.symm, l.used.trans (same.used.trans r.used.symm)⟩
    · simp only [Discv5.SendPacket.X86_64.packetBase, ctx]
    · simp only [Discv5.Action.X86_64.scratchField, ctx]
  obtain ⟨_, le, lrun⟩ := l.send.certified actual xcap
  obtain ⟨_, re, rrun⟩ := r.send.certified actual ycap
  have equalTranscript := _root_.X86_64.discv5_send_packet.equal.publicTrace _ _ _ _ _ _ _ _
    (comparison_entry le) (comparison_entry re) pub lrun rrun
  rw [l.send.exactChunks, r.send.exactChunks, equalTranscript]

end Discv5.SendWhoareyou.X86_64
