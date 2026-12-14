import ImportedProofs.Discv5ENRDecode.X86OptionalAction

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
open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {i n extent : Nat} {v : Cpu} {key value : Record}

open Rlp.Reference (WellFormed)

noncomputable def fieldEvents (base : Val) (layout : LinkLayout) (s : Cpu) (off : Nat)
    (wire : ByteArray) (key value : Record) : List ScanEvent :=
  if value.kind = .bytes then
    let k := wireRowBytes wire key
    let ptr := keyAddress s off value
    if k = KEY_ID then (identityEvents base (localBase s) ptr wire value).map ScanEvent.scalar
    else if k = KEY_IP then (ipv4Events base (outputBase s) ptr value.length).map ScanEvent.scalar
    else if k = KEY_UDP then udpEvents base layout s off wire value
    else if k = KEY_IP6 then (ipv6Events base (outputBase s) ptr value.length).map ScanEvent.scalar
    else if k = KEY_UDP6 then udp6Events base layout s off wire value
    else if k = keySecp256k1 then secpEvents base layout s off value
    else []
  else []

theorem ScanState.do_field (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (p : Published base s v t off wire n key value)
    (fit : value.kind = .bytes → value.offset + value.length ≤ wire.size) :
    FieldRun base layout a s t off wire rows value (action wire key value)
      (fieldEvents base layout s off wire key value) := by
  have pc := p.dest
  unfold fieldDest at pc
  unfold action fieldEvents
  by_cases bytes : value.kind = .bytes
  · simp only [if_pos bytes] at pc ⊢
    have args := p.arguments bytes
    have bound := fit bytes
    unfold selected at pc
    by_cases k0 : wireRowBytes wire key = KEY_ID
    · simp only [if_pos k0] at pc ⊢
      exact r.do_identity ctx img args bound pc
    simp only [if_neg k0] at pc ⊢
    by_cases k1 : wireRowBytes wire key = KEY_IP
    · simp only [if_pos k1] at pc ⊢
      exact r.do_ipv4 ctx img args bound pc
    simp only [if_neg k1] at pc ⊢
    by_cases k2 : wireRowBytes wire key = KEY_UDP
    · simp only [if_pos k2] at pc ⊢
      exact r.do_udp ctx img args bound pc
    simp only [if_neg k2] at pc ⊢
    by_cases k3 : wireRowBytes wire key = KEY_IP6
    · simp only [if_pos k3] at pc ⊢
      exact r.do_ipv6 ctx img args bound pc
    simp only [if_neg k3] at pc ⊢
    by_cases k4 : wireRowBytes wire key = KEY_UDP6
    · simp only [if_pos k4] at pc ⊢
      exact r.do_udp6 ctx img args bound pc
    simp only [if_neg k4] at pc ⊢
    by_cases k5 : wireRowBytes wire key = keySecp256k1
    · simp only [if_pos k5] at pc ⊢
      exact r.do_secp ctx img args bound pc
    simp only [if_neg k5] at pc ⊢
    exact ⟨t, .idle, r, rfl, rfl, pc⟩
  · simp only [if_neg bytes] at pc ⊢
    exact ⟨t, .idle, r, rfl, rfl, pc⟩

noncomputable def pairEvents (base : Val) (layout : LinkLayout) (s : Cpu) (off : Nat)
    (wire : ByteArray) (rows : Array Record) (i n : Nat) :=
  let key := recordAt rows i
  let value := recordAt rows (i+1)
  (publishEvents base s off wire i n key value).map ScanEvent.scalar ++
    fieldEvents base layout s off wire key value

theorem ScanState.apply_pair (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (wf : WellFormed rows wire)
    (pc : t.rip = base + 455#64) (setup : PairSetup s v t off wire rows i)
    (fit : (recordAt rows i).offset + (recordAt rows i).length ≤ wire.size) :
    let key := recordAt rows i
    let value := recordAt rows (i+1)
    ∃ z u, ScanPath base layout a t u 290 (pairEvents base layout s off wire rows i (pairCount s v.mem)) ∧
      ScanState s u a off wire rows ∧
      Published base s t z off wire (pairCount s v.mem) key value ∧
      u.regs.get .r15 = t.regs.get .r15 ∧
      fieldEffect s off wire value z.mem u.mem (action wire key value) ∧
      u.rip = if action wire key value = .reject then base + 1158#64 else base + 886#64 := by
  obtain ⟨_, z, first, publishEq, state, p⟩ := r.publish ctx.mapping.toCountRights ctx.output ctx.table ctx.names
    pc img.parent img.table setup fit ctx.small
  have path := ScanPath.parent first
  obtain ⟨u, last, final, cursor, effect, done⟩ := state.do_field ctx (img.after ctx path) p (by
    intro bytes
    have fields := (wf.record _ setup.present).2.2
    rw [bytes] at fields
    exact fields.2)
  have both := path.trans last
  rw [publishEq] at both
  exact ⟨z, u, both, final, p, cursor.trans p.retained, effect, done⟩

end Discv5.ENRDecode.X86_64
