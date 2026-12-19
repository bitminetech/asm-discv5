import ImportedProofs.Discv5OnHandshake.RISCV64VerifyPair

namespace Discv5.IDVerify.RISCV64
open OnHandshake (Pointers Source VerifyAreas VerifyData staticKey staticRegion verdict
  keyBuffers decodedHeader identity verify_areas VerifyRead)
open OnHandshake.RISCV64 (AtChild Resume Back)
open SendMessage (Layout Within)
open OnMessagePacket (challengeSlot callSP childArea local_slice Retained retained_outside)
open PacketEncode.RISCV64 (fixedRegs ramView view_word)
open AES128GHASH.RV64 (octets)
open Crypto.Baseline (Region)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Bucket.RISCV64 (Placement)
set_option maxRecDepth 25000
set_option maxHeartbeats 2200000

variable {base : OnHandshake.Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : OnHandshake.Input} {j : Nat} {src : Source} {s : CPU} {k : LinkLayout} {t : Machine} {p : Placement}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open SendMessage (offset_within offsets_apart disjoint_flip)
open SendMessage.Layout (atOffset)
open OnMessagePacket (packet_stack)

open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform VirtualState SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Hash.RISCV64 (RawDigestLoans wrapperFrame wrapperStack)
open Discv5.Imported.Secp256k1Verify.RISCV64 (destination)

theorem verify_all {out : Machine} {z : CPU}
    (c : Invocation k) (v : l.Valid d) (arch : l.isa = .riscv64)
    (bound : j < 32) (source : src.Bounded) (call : AtChild base l q .verify c.entered)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (peer : q.key = staticKey l src)
    (host : SignatureHost l p k c.entered c.cpu) (mem : c.layout = host.memory)
    (data : VerifyData l i j src (ramView p c.entered))
    (run : ObservedInvocation c.layout c.ordinary k (fun _ => none) 0 c.entered out c.cpu z) :
    SignatureArgs l j src c.cpu ∧ inputs c.cpu = identity i j src ∧
      Resume base l q .verify out ∧ fixedRegs out = fixedRegs c.entered ∧
      out.regs.get? .x10 = some (z.reg 10) ∧
      OnHandshake.VerifyResult l i j src (ramView p c.entered) (ramView p out) (z.reg 10) := by
  have args := signature_args call work state slot peer host.copies.view.regs
  have area := verify_areas v bound source
  have input := args.native (data.advance area (fun a x =>
    (host.byte host.copies.view _ (.inl x)).symm))
  have res := run.result
  have view : VirtualState host.memory out z := mem ▸ run.view
  obtain ⟨back,fixed,code⟩ := signature_return host.copies.view.regs view.regs res.abi
  have st := verify_stack v (host.stack call) call.aligned
  have dest := args.regions.2.2.2.2
  have inout (a : Addr) (x : (verdict l).Contains a) : Retained l a :=
    .inl (.inl (area.result.2 a x))
  refine ⟨args,input,back.resume arch call,fixed,code,?_,?_,?_,?_⟩
  · rw [res.status,input]
  · intro b test
    have word := res.validKey b (input ▸ test)
    rw [args.out] at word
    refine Eq.trans (PacketEncode.read64_agrees ?_) word
    intro u hu
    exact host.byte view _ (inout _ (caller_region_contains_offset _ area.result.1 u hu))
  · intro bad a ha
    rw [host.byte view _ (inout _ ha),host.byte host.copies.view _ (inout _ ha)]
    exact res.badKey (input ▸ bad) a (by rw [dest]; exact ha)
  · intro a keep miss
    rw [host.byte view _ keep,host.byte host.copies.view _ keep]
    have visible : c.layout.observed a := by
      rw [mem]
      exact host.copies.visible _ (.inr (.inl keep))
    exact run.read_only a visible
      (st.readOnly v (host.stack call) keep (by rw [dest]; exact miss))

end Discv5.IDVerify.RISCV64
