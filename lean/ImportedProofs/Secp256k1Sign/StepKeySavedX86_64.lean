import ImportedProofs.Secp256k1Sign.StepKeyRunX86_64
import ImportedProofs.Secp256k1Sign.StepScanFrameX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

variable {P : Word → Prop} {l : LinkLayout} {base : Word} {s u : Cpu} {n : Nat}

theorem KeyRun.saved {auth : OwnedKey.X86_64.Authority} {trace : List OwnedKey.X86_64.Access}
    (h : KeyRun l base s u n auth trace)
    (sep : ∀ a, P a → outsideKey l base s a) :
    ScanFrame P s u := by
  have equal := _root_.X86_64.discv5_owned_key.equal
  obtain ⟨_,sp,bx,bp,r12,r13,r14,_,df⟩ := equal.abi _ _ _ _ h.entry h.done
  have outside := (equal.memorySafety _ _ _ _ h.entry h.done).2
  refine ⟨?_,bx,bp,r12,r13,r14,df,h.done.2.2,fun a ha => ?_⟩
  · change u.regs.rsp = s.regs.rsp - 8 + 8 at sp
    rw [sp]
    bv_omega
  · rw [outside a (sep a ha).1]
    exact Discv5.Bucket.X86_64.writeN_outside s.mem _ _ (base+411) 8 (sep a ha).2

theorem KeyRun.resumed {auth : OwnedKey.X86_64.Authority} {trace : List OwnedKey.X86_64.Access}
    (h : KeyRun l base s u n auth trace)
    (sep : ∀ a, P a → outsideKey l base s a)
    (bad : canonical (base+710) = true) (ok : canonical (base+478) = true) : ScanFrame P s (keyResume u) := by
  have pc := h.done.2.1
  change u.rip = (s.mem.writeSize .q (s.regs.rsp-8) (base+411)).readSize .q (s.regs.rsp-8) at pc
  rw [Discv5.Bucket.X86_64.read_write_word] at pc
  have f := (key_path u base pc h.done.2.2 bad ok).2.2
  exact (h.saved sep).trans (f.scan_frame P)

end Discv5.Step.X86_64
