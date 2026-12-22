import ImportedProofs.Secp256k1Sign.StepRoundX86_64
import ImportedProofs.Secp256k1Sign.StepCheckName

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

structure NameRequest (base : Word) (s t : Cpu) (b : Stream) (p n : Nat) : Prop where
  site : t.rip = base+406 ↔ checkName b p n = true
  args : t.rip = base+406 →
    ∃ k, t.regs.rsi = BitVec.ofNat 64 k ∧
      KeyInput t.mem.read (position s) (limit s) b p (t.regs.rdi) k

theorem Round.name_request (r : Round l base b s p n t) (first : inScan base b s p n) :
    NameRequest base s (execute (visitPath s b p n) s) b p n := by
  have pc := first.1
  have pending := first.2.toPending
  have live := r.live
  have bad := r.bad
  have full := r.full
  have ok := r.ok
  have port := r.port
  have safe := r.safe
  let u := execute (headerPath s) s
  obtain ⟨k,h⟩ := classify s base pc live full bad pending
  have frm : Frame s u := by
    refine ⟨k.live,k.direction,k.memory,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [k.regs] <;> rfl
  have pos : position u = position s := frm.cursor
  have view := qword_view s.mem (position s) n
  rw [visitPath,execute_append]
  cases choice : head b p n with
  | done | malformed =>
    rw [choice] at h
    have no : u.rip ≠ base+406 := by unfold classified at h; rw [h]; bv_omega
    exact ⟨⟨fun eq => (no eq).elim,by simp [checkName,choice]⟩,fun eq => (no eq).elim⟩
  | item len tag =>
    rw [choice] at h
    have x := pending.item view ((pending.inspect view).trans choice)
    obtain ⟨ip,sz,tg⟩ := h
    have result := body_effect u base ip frm.live bad ok port safe
    rw [frm.memory,pos,sz,tg] at result
    have checked := x.legal view
    have selected := x.checkName_eq view choice
    cases outcome : probe (s.mem.readSize .q) (position s) len.toNat tag.toNat with
    | localResult valid =>
      rw [outcome] at result selected
      have no := result.1
      constructor
      · rw [selected,no]
        constructor
        · intro eq; split at eq <;> bv_omega
        · intro eq; contradiction
      · intro eq
        rw [no] at eq
        split at eq <;> bv_omega
    | owned addr k =>
      rw [outcome] at result selected checked
      constructor
      · rw [selected,result.1]; exact ⟨fun _ => rfl,fun _ => rfl⟩
      · intro _
        refine ⟨k,result.2.2.1,?_⟩
        rw [result.2.1,result.2.2.2.memory,frm.memory]
        exact checked

end Discv5.Step.X86_64
