import ImportedProofs.Secp256k1LiftX.X86_64.RejectionReplay
import ImportedProofs.Secp256k1PointAffine.X86_64.PowerAdmission
import Proofs.P256ModPow.X86CallPath

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte Event)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

def CallSite.enter (site : CallSite) (s : Cpu) : Cpu :=
  step site.op (execute site.prepare s)

theorem CallSite.call_checked (site : CallSite) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk instructions site.callOffset = some site.op ∧
      site.callOffset + site.op.len ≤ byteLength instructions ∧ site.callOffset < 2 ^ 64 := by
  cases site <;> decide +kernel

def CallSite.enterTrace (site : CallSite) (s : Cpu) : List Event :=
  parentTrace site.prepare s ++
    [((execute site.prepare s).rip, site.op, [⟨true, (execute site.prepare s).regs.get .rsp - 8#64, 8⟩])]

theorem CallSite.enter_replay_exact (site : CallSite) {base : Val} {s : Cpu} {a : Authority}
    (pc : s.rip = base + BitVec.ofNat 64 site.startOffset)
    (live : s.ms = none) (image : loaded instructions base s)
    (rights : CodeAuthority instructions base a) (grants : DataGrants a site.prepare s)
    (slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p →
      canonical p = true ∧ a.writable p) :
    LinkedReplay (family base) a s (site.enterTrace s) (site.enter s) := by
  let t := execute site.prepare s
  have prepared : Prepared site s t := site.prepare_effect s live
  have prep := path_replay_exact (call_prepare_checked site) pc image rights grants prepared.live
  have retained := prep.keeps_code ⟨rights.code, rights.separate⟩ image
  have atCall : t.rip = base + BitVec.ofNat 64 site.callOffset := by
    rw [prepared.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    cases site <;> decide
  obtain ⟨parsed, size, fit⟩ := site.call_checked
  have fetched : Crypto.X86_64.FieldReplay.fetch decodeChunk instructions
      ((family base).address .lift) t = some site.op := by
    rw [show (family base).address .lift = base by exact BitVec.add_zero _]
    exact fetch_loaded retained atCall fit parsed
  have allowed : PermittedAccesses a t site.op [⟨true, t.regs.get .rsp - 8#64, 8⟩] := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, within, rfl⟩
      change i < site.op.len at within
      rw [atCall, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact rights.code _ (by omega)
    · intro access hit p touched
      have same : access = ⟨true, t.regs.get .rsp - 8#64, 8⟩ := List.mem_singleton.mp hit
      subst access
      rw [prepared.stack] at touched
      exact slot p touched
  exact prep.append (site.replay prepared.live fetched allowed)

theorem CallSite.enter_replay (site : CallSite) {base : Val} {s : Cpu} {a : Authority}
    (pc : s.rip = base + BitVec.ofNat 64 site.startOffset)
    (live : s.ms = none) (image : loaded instructions base s)
    (rights : CodeAuthority instructions base a) (grants : DataGrants a site.prepare s)
    (slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p →
      canonical p = true ∧ a.writable p) :
    ∃ trace, LinkedReplay (family base) a s trace (site.enter s) :=
  ⟨_, site.enter_replay_exact pc live image rights grants slot⟩

structure Called (site : CallSite) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 site.targetOffset
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  destination : t.regs.get .rdi = (site.pointers s).1
  left : t.regs.get .rsi = (site.pointers s).2.1
  right : t.regs.get .rdx = (site.pointers s).2.2
  modulus : t.regs.get .rcx = s.regs.get .r15
  output : t.regs.get .rbx = s.regs.get .rbx
  input : t.regs.get .rbp = s.regs.get .rbp
  table : t.regs.get .r15 = s.regs.get .r15
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64)
    (base + BitVec.ofNat 64 (site.callOffset + 5))
  live : t.ms = none

theorem CallSite.enter_effect (site : CallSite) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.startOffset)
    (live : s.ms = none) (target : canonical (base + BitVec.ofNat 64 site.targetOffset) = true) :
    Called site base s (site.enter s) := by
  let t := execute site.prepare s
  have prepared : Prepared site s t := site.prepare_effect s live
  have atCall : t.rip = base + BitVec.ofNat 64 site.callOffset := by
    rw [prepared.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    cases site <;> decide
  change Called site base s (step site.op t)
  rw [site.call_effect base t prepared.live atCall target]
  exact ⟨rfl, by rw [Regs.get_set_same, prepared.stack],
    by rw [Regs.get_set_ne _ _ _ _ (by decide), prepared.destination],
    by rw [Regs.get_set_ne _ _ _ _ (by decide), prepared.left],
    by rw [Regs.get_set_ne _ _ _ _ (by decide), prepared.right],
    by rw [Regs.get_set_ne _ _ _ _ (by decide), prepared.modulus],
    by rw [Regs.get_set_ne _ _ _ _ (by decide), prepared.output],
    by rw [Regs.get_set_ne _ _ _ _ (by decide), prepared.input],
    by rw [Regs.get_set_ne _ _ _ _ (by decide), prepared.table],
    by rw [prepared.memory, prepared.stack], prepared.live⟩

theorem CallSite.enter_keeps_tag (site : CallSite) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.startOffset)
    (live : s.ms = none) (target : canonical (base + BitVec.ofNat 64 site.targetOffset) = true) :
    (site.enter s).regs.get .r12 = s.regs.get .r12 := by
  let t := execute site.prepare s
  have prepared : Prepared site s t := site.prepare_effect s live
  have atCall : t.rip = base + BitVec.ofNat 64 site.callOffset := by
    rw [prepared.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    cases site <;> decide
  unfold CallSite.enter
  rw [site.call_effect base t prepared.live atCall target]
  exact (Regs.get_set_ne _ _ _ _ (by decide)).trans (site.prepare_keeps_tag s live)

open Discv5.Imported.Secp256k1PointAffine.X86_64
  (AuthorityWithin PowerAdmission restrict_authority_within)
open Crypto.P256.ModPow.X86_64 (Invocation)

theorem weaken_replay {Image : Type} {f : Crypto.X86_64.Linked.Family Image}
    {child parent : Authority} {s t : Cpu} {trace}
    (rights : AuthorityWithin child parent) (path : LinkedReplay f child s trace t) :
    LinkedReplay f parent s trace t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (AuthorityWithin.grants rights grants) ih

theorem replay_candidate {base : Val} {s : Cpu} {a : Authority}
    (admitted : PowerAdmission (Routine.address base .power) s a) :
    LinkedReplay (family base) a s admitted.invocation.trace admitted.invocation.returned :=
  lift_power_replay (weaken_replay (restrict_authority_within _ _) admitted.invocation.execution)

end Discv5.Imported.Secp256k1LiftX.X86_64
