import ImportedProofs.Secp256k1Sign.DatagramPairedARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Completed Entry)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.PacketDecode.ARM64 (stackBuffer)
open Crypto.Baseline (Region)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] runDecoded Memory.read8 Memory.read64 dispatch normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : State}
  {xs ys : List Copy.ARM64.Observation}


structure AtSite (base stack : Word) (part : Block) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (offset part)
  top : s.sp = stack
  live : s.status = .Running
  access : BlockAccess s part

structure FrontFields (base stack : Word) (b : Buffers) (i : Input) (s t u : State) : Prop where
  enter : AtSite base stack .entry s
  first : AtSite base (stack-96) (.call .copyEndpoint) (runDecoded prepare s)
  test : AtSite base (stack-96) .family t
  family : familyWord t = i.sender.family
  read : incoming t = b.scratch
  clear : familyWord t = 4#64 → AtSite base (stack-96) .clear (dispatch t)
  zero : incoming (dispatch t) = b.scratch
  stage : AtSite base (stack-96) .packet (normalized t)
  ctx : incoming (normalized t) = b.scratch
  event : eventLen (normalized t) = b.event+48
  second : AtSite base (stack-96) (.call .copyPacket) (runDecoded packetArgs (normalized t))
  decode : AtSite base (stack-96) .decode u
  scratch : incoming u = b.scratch
  last : AtSite base (stack-96) (.call .packetDecode) (runDecoded decodeArgs u)

theorem CopiedPacket.fields (p : CopiedPacket l b i s t u xs ys)
    (live : s.status = .Running) (read : BlockAccess u .decode) :
    FrontFields s.pc s.sp b i s t u := by
  have a := p.start
  have o := open_frame s a.frame
  have h := a.prepare p.first p.transfer
  obtain ⟨_,pc,sp,ok,kept,_⟩ := a.first.result p.first
  change t.pc = s.pc+52 at pc
  change t.sp = s.sp-96 at sp
  obtain ⟨_,_,_,ptr,ev,_⟩ := entry_shape l s a.frame
  have ctx : t.readReg64 (.gpr 28) = b.scratch :=
    (congrArg (fun q : State => q.readReg64 (.gpr 28)) kept).trans (ptr.trans a.scratch)
  have event : t.readReg64 .x19 = b.event :=
    (congrArg (fun q : State => q.readReg64 .x19) kept).trans (ev.trans a.event)
  obtain ⟨atClear,mem,running,top,reg⟩ := family_effect t _ pc p.transfer.read
  have write : familyWord t = 4#64 → BlockAccess t .clear :=
    fun f => p.transfer.clear (h.family.symm.trans f)
  obtain ⟨ip,_,ready,stack,regs⟩ := normalize_effect t _ pc p.transfer.read write
  obtain ⟨call,go,stay,_⟩ := packet_effect _ p.transfer.stage
  rw [ip,BitVec.add_assoc] at call
  obtain ⟨_,next,base,valid,scratch,_⟩ := h.copied a p.first p.second
  obtain ⟨last,_,done,back,_⟩ := decode_effect u read
  rw [next,BitVec.add_assoc] at last
  refine ⟨⟨by change _ = _ + 0#64; simp,rfl,live,a.frame⟩,
    ⟨o.pc,o.stack,o.live.trans live,trivial⟩,⟨pc,sp,ok,p.transfer.read⟩,h.family,ctx,?_,
    (reg 28 (by decide)).trans ctx,⟨ip,stack.trans sp,ready.trans ok,p.transfer.stage⟩,
    (regs 28 (by decide)).trans ctx,?_,
    ⟨call,stay.trans (stack.trans sp),go.trans (ready.trans ok),trivial⟩,
    ⟨next,base,valid,read⟩,scratch,⟨last,back.trans base,done.trans valid,trivial⟩⟩
  · intro four
    rw [if_pos four] at atClear
    refine ⟨atClear,top.trans sp,running.trans ok,?_⟩
    change BlockAccess (dispatch t) .clear
    simp only [BlockAccess,incoming,mem,reg 28 (by decide)]
    exact write four
  · exact congrArg (· + 48) ((regs 19 (by decide)).trans event)

end Discv5.OnDatagram.ARM64
