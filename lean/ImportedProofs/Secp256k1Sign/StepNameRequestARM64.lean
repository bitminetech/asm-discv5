import ImportedProofs.Secp256k1Sign.StepRoundARM64
import ImportedProofs.Secp256k1Sign.StepCheckName

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

structure NameRequest (base : Word) (s t : State) (b : Stream) (p n : Nat) : Prop where
  site : t.pc = base+380 ↔ checkName b p n = true
  args : t.pc = base+380 →
    ∃ k, t.readReg64 .x1 = BitVec.ofNat 64 k ∧
      KeyInput t.mem.read8 (position s) (limit s) b p (t.readReg64 .x0) k

theorem Round.name_request (r : Round l base b s p n t) (first : inScan base b s p n) :
    NameRequest base s (runDecoded (visitPath s b p n) s) b p n := by
  have pc := first.1
  have pending := first.2.toPending
  have read := r.read
  let u := runDecoded (headerPath s) s
  obtain ⟨k,h⟩ := classify s base pc pending read
  have frm : Frame s u := ⟨k.live,k.stack,k.memory,fun r hi => by
      rw [k.args r hi]
      have ne : r ≠ 0#5 := by bv_omega
      simp [State.writeReg64,State.readReg64,RegFile.write,RegFile.read,ne]⟩
  have pos : position u = position s := frm.args 24 (by decide)
  have view := word_view s.mem (position s) n
  rw [visitPath,run_append]
  cases choice : head b p n with
  | done | malformed =>
    rw [choice] at h
    have no : u.pc ≠ base+380 := by unfold classified at h; rw [h]; bv_omega
    exact ⟨⟨fun eq => (no eq).elim,by simp [checkName,choice]⟩,fun eq => (no eq).elim⟩
  | item len tag =>
    rw [choice] at h
    have x := pending.item view ((pending.inspect view).trans choice)
    obtain ⟨ip,sz,tg⟩ := h
    have result := body_effect u base ip (by
      intro j room aligned
      rw [sz] at room
      rw [frm.memory,pos]
      exact read _ (room.trans x.fits) aligned)
    rw [frm.memory,pos,sz,tg] at result
    have checked := x.legal view
    have selected := x.checkName_eq view choice
    cases outcome : probe (s.mem.read64) (position s) len.toNat tag.toNat with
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

end Discv5.Step.ARM64
