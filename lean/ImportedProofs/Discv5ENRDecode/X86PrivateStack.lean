import ImportedProofs.Discv5ENRDecode.X86Deployment

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Baseline (Region BorrowScope CallAccess DataRace)
open Crypto.X86_64 (Event Environment platformState)
open Discv5.IDVerify.X86_64 (verifierRegion)

variable {layout : LinkLayout} {d : Deployment layout} {out : Cpu} {obs : List Observation}

theorem Invocation.saved {c : Invocation d} {p : Val}
    (small : (p - savedBase c.cpu).toNat < 48) : d.stack.Contains p := by
  have room := c.storage.stackRoom
  rw [savedBase, c.stack] at small
  unfold Deployment.stack Region.Contains
  dsimp
  bv_omega

theorem Invocation.outsideSaved (c : Invocation d) {p : Val}
    (buf : d.scratch.Contains p ∨ d.out.Contains p) : 48 ≤ (p - savedBase c.cpu).toNat := by
  by_contra bad
  have onStack := Invocation.saved (c := c) (Nat.lt_of_not_ge bad)
  exact buf.elim (fun h => c.storage.scratchStack p ⟨h, onStack⟩)
    (fun h => c.storage.outputStack p ⟨h, onStack⟩)

theorem status_small_iff (capacity : Nat) (wire : ByteArray) :
    outcomeStatus (reference capacity wire) = 1#64 ↔ capacity < 10240 := by
  unfold reference referenceUsing
  split
  · exact iff_of_true rfl (by assumption)
  · rename_i enough
    split <;> exact iff_of_false (by simp [outcomeStatus]) enough

def Invocation.Exec (c : Invocation d) (obs : List Observation) (out : Cpu) :=
  Execution d.base layout c.caller c.point c.verify d.sha d.keccak (shaRelocation layout)
    (keccakRelocation layout) c.cpu d.encoded.bytes c.off c.wire c.cpu obs out

structure Invocation.Completed (c : Invocation d) (obs : List Observation) (out : Cpu) : Prop where
  path : c.Exec obs out
  atReturn : out.rip = returnPC c.cpu
  first : BeforeReturn (returnPC c.cpu) obs

structure Invocation.Published (c : Invocation d) (out : Cpu) : Prop where
  status : out.regs.get .rax = outcomeStatus (reference d.scratch.bytes c.wire)
  success : ∀ r, reference d.scratch.bytes c.wire = .checked r →
    r.publish = .ok (readOctets out.mem d.output 3208)
  capacity : out.regs.get .rax = 1#64 ↔ d.scratch.bytes < 10240
  short : d.scratch.bytes < 10240 → ∀ p, d.scratch.Contains p ∨ d.out.Contains p →
    out.mem.read p = c.cpu.mem.read p

theorem Invocation.publish (c : Invocation d) (h : Finished c.cpu out c.wire) :
    c.Published out := by
  have status := h.status
  rw [c.header] at status
  refine ⟨status, ?_, by rw [status]; exact status_small_iff _ _, ?_⟩
  · intro r ok
    rw [← c.header] at ok
    simpa only [outputBase, c.dst] using h.published r ok
  · intro short p hit
    exact h.small (by rwa [c.header]) p (c.outsideSaved hit)

theorem Invocation.complete (c : Invocation d) :
    ∃ obs out, c.Completed obs out ∧ c.Published out ∧ SerialResult d.scope c.cpu out c.wire obs := by
  obtain ⟨out, obs, path, ok⟩ := c.entry.serial c.grants c.forward
  obtain ⟨_, ret⟩ := ok.finished.returned
  exact ⟨obs, out, ⟨path, ret.pc, path.first c.external⟩, c.publish ok.finished, ok⟩

end Discv5.ENRDecode.X86_64
