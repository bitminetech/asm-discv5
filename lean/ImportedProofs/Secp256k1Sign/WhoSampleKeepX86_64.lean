import ImportedProofs.Secp256k1Sign.WhoIVTraceX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView Event)
open Discv5.Random.X86_64
open Discv5.SendMessage (Generator Within)

set_option maxRecDepth 32000
set_option maxHeartbeats 2100000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}

variable {site : Sample} {off : BitVec 64}


open Crypto.HMACSHA256.X86_64 (savedBase)
theorem Intact.sample {sha d auth tr} (h : Intact s i u)
    (call : SampleCall l s i j site off u)
    (sub : Within (Reseed.X86_64.privateStack u) i.layout.stack)
    (entry : Entry (target l s.rip site.edge) sha d u auth)
    (run : SampleRun site l s i sha d auth u v tr) : Intact s i v := by
  have keep := (_root_.X86_64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ entry run.1).1
  have count : countState u = i.layout.cursor := by
    unfold countState
    rw [show u.regs.get .rdi = _ from call.source]
    rfl
  refine ⟨h.valid,h.free,h.actions,h.queue.trans
    (draw_actions (site := site) call.source call.dest entry run.1 h.valid sub),?_⟩
  intro b hb
  obtain ⟨cursor,_,buf⟩ := outside_held h.valid (h.free b hb)
  have st : ¬(Reseed.X86_64.privateStack u).Contains (savedBase s + BitVec.ofNat 64 b) := by
    rw [Reseed.X86_64.privateStack,show u.regs.get .rsp = _ from call.stack]
    have addr : savedBase s + BitVec.ofNat 64 b = s.regs.rsp - 64 + BitVec.ofNat 64 (16+b) := by
      change s.regs.rsp - 48#64 + _ = _
      rw [BitVec.ofNat_add]
      bv_omega
    rw [addr]
    exact below_saved (s.regs.rsp - 64) 664 (16+b) (by omega)
  rw [← count] at cursor
  have dest := buf site
  rw [← call.dest] at dest
  exact (keep _ st cursor dest).trans (h.saved b hb)

end Discv5.OnWhoareyou.X86_64
