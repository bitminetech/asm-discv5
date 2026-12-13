import ImportedProofs.Secp256k1PointAffine.X86_64.Entry

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X25519.Invert.X86_64 (LinkedForm linked_platform)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses localAccesses_overlay execute_live_before)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModPow.X86_64 (checkForm checked_form linear next_pc)

inductive Image where
  | wrapper | exponentiate | multiply

def powBase (base : Val) : Val := base + BitVec.ofNat 64 exponentiateOffset

def familyAt (base : Val) : Family Image where
  bytes
    | .wrapper => instructions
    | .exponentiate => (Crypto.P256.ModPow.X86_64.familyAt (powBase base)).bytes .power
    | .multiply => (Crypto.P256.ModPow.X86_64.familyAt (powBase base)).bytes .multiply
  address
    | .wrapper => base
    | .exponentiate => (Crypto.P256.ModPow.X86_64.familyAt (powBase base)).address .power
    | .multiply => (Crypto.P256.ModPow.X86_64.familyAt (powBase base)).address .multiply
  decoder
    | .wrapper => decodeChunk
    | .exponentiate => (Crypto.P256.ModPow.X86_64.familyAt (powBase base)).decoder .power
    | .multiply => (Crypto.P256.ModPow.X86_64.familyAt (powBase base)).decoder .multiply
  form
    | .wrapper => LinkedForm
    | .exponentiate => (Crypto.P256.ModPow.X86_64.familyAt (powBase base)).form .power
    | .multiply => (Crypto.P256.ModPow.X86_64.familyAt (powBase base)).form .multiply
  observes
    | .wrapper => localAccesses
    | .exponentiate => (Crypto.P256.ModPow.X86_64.familyAt (powBase base)).observes .power
    | .multiply => (Crypto.P256.ModPow.X86_64.familyAt (powBase base)).observes .multiply
  observes_overlay := by
    intro r s m i
    cases r
    · exact localAccesses_overlay s m i
    · exact (Crypto.P256.ModPow.X86_64.familyAt (powBase base)).observes_overlay .power s m i
    · exact (Crypto.P256.ModPow.X86_64.familyAt (powBase base)).observes_overlay .multiply s m i
  memory_effect := by
    intro r i kind s m data live seen same
    cases r
    · exact LinkedForm.memory_effect kind s m data live seen same
    · exact (Crypto.P256.ModPow.X86_64.familyAt (powBase base)).memory_effect kind s m data live seen same
    · exact (Crypto.P256.ModPow.X86_64.familyAt (powBase base)).memory_effect kind s m data live seen same
  platform := by
    intro r i kind s live
    cases r
    · exact linked_platform kind s live
    · exact (Crypto.P256.ModPow.X86_64.familyAt (powBase base)).platform kind s live
    · exact (Crypto.P256.ModPow.X86_64.familyAt (powBase base)).platform kind s live

structure AuthorityWithin (child parent : Authority) : Prop where
  read : ∀ p, child.readable p → parent.readable p
  write : ∀ p, child.writable p → parent.writable p
  exec : ∀ p, child.executable p → parent.executable p

theorem AuthorityWithin.grants {child parent : Authority} (h : AuthorityWithin child parent)
    {s : Cpu} {i : Instr} {events} (before : PermittedAccesses child s i events) :
    PermittedAccesses parent s i events := by
  refine ⟨fun p seen => ⟨(before.1 p seen).1, h.exec _ (before.1 p seen).2⟩, ?_⟩
  intro op member p hit
  have access := before.2 op member p hit
  refine ⟨access.1, ?_⟩
  cases writes : op.write
  · exact h.read p (by simpa only [writes, Bool.false_eq_true, if_false] using access.2)
  · exact h.write p (by simpa only [writes, if_true] using access.2)

theorem lift_child {base : Val} {child parent : Authority} {s t : Cpu} {events : List Event}
    (run : LinkedReplay (Crypto.P256.ModPow.X86_64.familyAt (powBase base)) child s events t)
    (rights : AuthorityWithin child parent) : LinkedReplay (familyAt base) parent s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t img op events data live fetched form seen grants _ ih =>
    cases img
    · exact LinkedReplay.step (family := familyAt base) (r := .exponentiate)
        live fetched form seen (rights.grants grants) ih
    · exact LinkedReplay.step (family := familyAt base) (r := .multiply)
        live fetched form seen (rights.grants grants) ih

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: rest => decide (decodeAt off = some i ∧ off + i.len ≤ 176 ∧ off < 2 ^ 64) &&
      checkForm i && (rest.isEmpty || linear i) && checkFragment (off + i.len) rest

private theorem fetch_rights {base : Val} {a : Authority} {s : Cpu} {off : Nat} {i : Instr}
    (rights : CodeAuthority instructions base a) (pc : s.rip = base + BitVec.ofNat 64 off)
    (fits : off + i.len ≤ 176) :
    ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p := by
  rintro _ ⟨j, inside, rfl⟩
  change j < i.len at inside
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact rights.code _ (by rw [image_extent]; omega)

theorem fragment_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkFragment off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (data : DataGrants a ops s) (live : (execute ops s).ms = none) :
    LinkedReplay (familyAt base) a s (publicEvents ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨decoded, fits, bound⟩, shape⟩, sequential⟩, rest⟩ := checked
    obtain ⟨⟨events, observed, grants⟩, remaining⟩ := data
    have access : PermittedAccesses a s i events := ⟨fetch_rights rights pc fits, grants⟩
    have prior := execute_live_before (i :: tail) s live
    have fetched := fetch_loaded code pc bound decoded
    have attach {out : Cpu} {ev : List Event} (later : LinkedReplay (familyAt base) a (step i s) ev out) :
        LinkedReplay (familyAt base) a s ((s.rip, i, events) :: ev) out :=
      LinkedReplay.step (family := familyAt base) (r := .wrapper)
        prior fetched (checked_form shape) observed access later
    cases tail with
    | nil =>
      simpa only [publicEvents, observed, Option.getD_some] using (attach (.nil _))
    | cons j js =>
      have following := execute_live_before (j :: js) (step i s) live
      have counter := next_pc shape prior following (by simpa using sequential)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at counter
      have loadedAfter := (attach (.nil _)).keeps_code rights code
      have later := ih rest counter loadedAfter remaining live
      simpa only [publicEvents, observed, Option.getD_some] using attach later

theorem entry_checked : checkFragment 0 entry = true := by decide +kernel
theorem leave_checked : checkFragment 0xa1 leave = true := by decide +kernel

theorem call_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {d : Val}
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a) (live : s.ms = none)
    (bound : off < 2 ^ 64) (fits : off + 5 ≤ 176) (decoder : decodeAt off = some ⟨.call (.rel d), 5⟩)
    (slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (familyAt base) a s [(s.rip, ⟨.call (.rel d), 5⟩, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]
      (step ⟨.call (.rel d), 5⟩ s) := by
  have fetched := fetch_loaded code pc bound decoder
  have grants : PermittedAccesses a s ⟨.call (.rel d), 5⟩ [⟨true, s.regs.get .rsp - 8#64, 8⟩] := by
    refine ⟨fetch_rights rights pc fits, ?_⟩
    intro i occurs p touch
    obtain rfl := List.mem_singleton.mp occurs
    exact slot p touch
  have form : LinkedForm (⟨.call (.rel d), 5⟩ : Instr) := .directCall d rfl
  exact LinkedReplay.step (family := familyAt base) (r := .wrapper) live fetched form rfl grants (.nil _)

theorem plain_public {ops : List Instr} {s t : Cpu} (pc : s.rip = t.rip)
    (left : (execute ops s).ms = none) (right : (execute ops t).ms = none)
    (plain : ∀ i ∈ ops, checkForm i = true ∧ linear i = true ∧ ∀ u, localAccesses u i = some []) :
    publicEvents ops s = publicEvents ops t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons op trailing ih =>
    obtain ⟨shape, linearStep, noData⟩ := plain op List.mem_cons_self
    have leftLive := execute_live_before (op :: trailing) s left
    have rightLive := execute_live_before (op :: trailing) t right
    change (execute trailing (step op s)).ms = none at left
    change (execute trailing (step op t)).ms = none at right
    have nextS := next_pc shape leftLive (execute_live_before trailing (step op s) left) linearStep
    have nextT := next_pc shape rightLive (execute_live_before trailing (step op t) right) linearStep
    have next := nextS.trans ((congrArg (· + BitVec.ofNat 64 op.len) pc).trans nextT.symm)
    simp only [publicEvents, noData, Option.getD_some, pc,
      ih next left right (fun i member => plain i (List.mem_cons_of_mem _ member))]

end Discv5.Imported.Secp256k1PointAffine.X86_64
