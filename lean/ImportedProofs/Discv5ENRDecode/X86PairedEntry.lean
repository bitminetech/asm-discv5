import ImportedProofs.Discv5ENRDecode.X86PairedParse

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

open Rlp.Reference (Record recordAt)
open Crypto.X86_64 (Event)
open Discv5.Hash.X86_64 (allEvents)

variable {base sha keccak : Val} {layout : LinkLayout} {sw kw : UInt32}
  {a b pointAuth verifyAuth : Authority} {s t u v w x y z : Cpu} {extent off : Nat}
  {wire : ByteArray} {rows : Array Record} {one two : List Event} {fuel : Nat}
  {e : Edge} {n : Nat}

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000


variable {events other : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace second : List Rlp.Baseline.Event}

theorem Paired.clear (l : EntryRights base layout a s) (r : EntryRights base layout a v)
    (regs : s.regs = v.regs) (fits : 10240 ≤ scratchCapacity s) (fits' : 10240 ≤ scratchCapacity v)
    (lc : Cleared base layout a s t events) (rc : Cleared base layout a v w other) :
    Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire s t v w := by
  have eq : clearPrefixTrace layout s = clearPrefixTrace layout v := by
    simp only [l.clear_events fits, r.clear_events fits', clearSetupEvents, checkEvents, callSlot, regs]
  refine ⟨_, .clear lc, ?_⟩
  rw [eq, lc.same_events rc l r regs]
  exact .clear rc

theorem Paired.parse (l : CountRights base layout a s wire) (r : CountRights base layout a v wire)
    (regs : s.regs = v.regs)
    (lc : Cleared base layout a s t events) (rc : Cleared base layout a v w other)
    (p : Parsed base layout a s t u extent off wire len trace)
    (q : Parsed base layout a v w x extent off wire len second) :
    Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x := by
  have eq : parseTrace layout t = parseTrace layout w := by
    simp only [l.parse_events lc len, r.parse_events rc len, parseSetupEvents, lengthEvents, callSlot, regs]
  refine ⟨_, .parse p, ?_⟩
  rw [eq, p.same_events q regs]
  exact .parse q

theorem DecoderEntry.pair (l : DecoderEntry base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire)
    (r : DecoderEntry base layout a pointAuth verifyAuth sha keccak sw kw v extent off wire) (regs : s.regs = v.regs)
    (cap : scratchCapacity s = scratchCapacity v) :
    CommonReturn base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire s v := by
  by_cases fits : 10240 ≤ scratchCapacity s
  · have fits' := fits.trans (Nat.le_of_eq cap)
    have h := l.count fits
    have k := r.count fits'
    by_cases inside : 0 < wire.size ∧ wire.size ≤ 300
    · have left := l.context fits inside
      have right := r.context fits' inside
      obtain ⟨t, _, lc⟩ := h.toClearRights.clear fits
      obtain ⟨w, _, rc⟩ := k.toClearRights.clear fits'
      obtain ⟨u, _, p⟩ := left.scan.mapping.parse lc inside
      obtain ⟨x, _, q⟩ := right.scan.mapping.parse rc inside
      exact Paired.finish (.clear l.gate r.gate regs fits fits' lc rc)
        (Paired.finish (.parse h k regs lc rc p q) (left.pair_parse right regs fits lc rc p q))
    · obtain ⟨_, t, _, _, u, lc, steps, eq, done, _⟩ := h.reject_length fits (by omega)
      obtain ⟨_, w, _, _, x, rc, steps', eq', done', _⟩ := k.reject_length fits' (by omega)
      refine Paired.finish (.clear l.gate r.gate regs fits fits' lc rc)
        ⟨u, x, .parent steps.1 steps'.1 ?_, done.pc, done'.pc⟩
      simp only [eq, eq', lengthEvents, rejectEvents, leaveEvents, regs]
  · have short := Nat.lt_of_not_ge fits
    obtain ⟨_, t, path, eq, done, _⟩ := l.gate.small short
    obtain ⟨_, w, path', eq', done', _⟩ := r.gate.small (cap ▸ short : scratchCapacity v < 10240)
    refine ⟨t, w, .parent path.1 path'.1 ?_, done.pc, done'.pc⟩
    simp only [eq, eq', checkEvents, leaveEvents, regs]

end Discv5.ENRDecode.X86_64
