import ImportedProofs.Secp256k1Sign.StepRoundRISCV64
import ImportedProofs.Secp256k1Sign.StepCheckName

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

structure NameRequest (base : Word) (s t : CPU) (b : Stream) (p n : Nat) : Prop where
  site : t.pc = base+300 ↔ checkName b p n = true
  args : t.pc = base+300 →
    ∃ k, t.reg 11 = BitVec.ofNat 64 k ∧
      KeyInput t.mem.read8 (s.reg 22) (s.reg 23) b p (t.reg 10) k

theorem Round.name_request (_r : Round l base b s p n t) (first : inScan base b s p n) :
    NameRequest base s (execute (visitPath s b p n) s) b p n := by
  have pc := first.1
  have pending := first.2.toPending
  let u := execute (headerPath s) s
  obtain ⟨k,_,h⟩ := classify s base pc pending
  have frm : Frame s u := ⟨k.memory,k.stack,k.node,fun r hi _ => k.args r hi⟩
  have pos : u.reg 22 = s.reg 22 := frm.args 22 (by decide) (by decide)
  have view := word_view s.mem (s.reg 22) n
  rw [visitPath,run_append]
  cases choice : head b p n with
  | done | malformed =>
    rw [choice] at h
    have no : u.pc ≠ base+300 := by unfold classified at h; rw [h]; bv_omega
    exact ⟨⟨fun eq => (no eq).elim,by simp [checkName,choice]⟩,fun eq => (no eq).elim⟩
  | item len tag =>
    rw [choice] at h
    have x := pending.item view ((pending.inspect view).trans choice)
    obtain ⟨ip,sz,tg⟩ := h
    have result := body_effect u base ip
    rw [frm.memory,pos,sz,tg] at result
    have checked := x.legal view
    have selected := x.checkName_eq view choice
    cases outcome : probe (s.mem.read64) (s.reg 22) len.toNat tag.toNat with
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

end Discv5.Step.RISCV64
