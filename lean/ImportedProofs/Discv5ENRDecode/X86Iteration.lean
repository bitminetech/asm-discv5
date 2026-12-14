import ImportedProofs.Discv5ENRDecode.X86LocalEffect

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

variable {prev : Option Record} {flags : Val}

def nextIndex (rows : Array Record) (i : Nat) := i + 1 + (recordAt rows (i + 1)).items

def pairAction (wire : ByteArray) (rows : Array Record) (i : Nat) :=
  action wire (recordAt rows i) (recordAt rows (i+1))

def Iteration (s : Cpu) (off : Nat) (wire : ByteArray) (rows : Array Record)
    (i n : Nat) (m m' : Mem) : Prop :=
  ∃ start after, Unchanged m start (outputBase s) 3208 ∧
    (∀ j, ∀ hj : j < wire.size,
      (pairMemory s start n (recordAt rows i) (recordAt rows (i+1))).read
        (dataBase s off + BitVec.ofNat 64 j) = wire[j].toBitVec) ∧
    fieldEffect s off wire (recordAt rows (i+1))
      (pairMemory s start n (recordAt rows i) (recordAt rows (i+1))) after (pairAction wire rows i) ∧
    Unchanged after m' (outputBase s) 3208

structure Cursor (base : Val) (s t : Cpu) (off : Nat) (wire : ByteArray)
    (i n : Nat) (flags : Val) (prev : Option Record) : Prop where
  pc : t.rip = base + 295#64
  index : (t.regs.get .r15).toNat = i
  count : pairCount s t.mem = n
  before : priorKey s t.mem off wire prev
  mask : localRead s t.mem 24 = flags

noncomputable def iterationEvents (base : Val) (layout : LinkLayout) (s : Cpu) (off : Nat)
    (wire : ByteArray) (rows : Array Record) (i n : Nat) :=
  let first := pairEvents base layout s off wire rows i n
  if pairAction wire rows i = .reject then first else first ++ (advanceEvents base s i).map ScanEvent.scalar

theorem ScanState.iterate (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (wf : WellFormed rows wire)
    (pc : t.rip = base + 455#64) (setup : PairSetup s v t off wire rows i)
    (index : (v.regs.get .r15).toNat = i)
    (fit : (recordAt rows i).offset + (recordAt rows i).length ≤ wire.size) :
    ∃ u, ScanPath base layout a t u 322 (iterationEvents base layout s off wire rows i (pairCount s v.mem)) ∧
      ScanState s u a off wire rows ∧
      ((pairAction wire rows i = .reject ∧ u.rip = base + 1158#64) ∨
       (pairAction wire rows i ≠ .reject ∧
         Cursor base s u off wire (nextIndex rows i) (pairCount s v.mem + 1)
           (localRead s v.mem 24 ||| (pairAction wire rows i).mask) (some (recordAt rows i)) ∧
         Iteration s off wire rows i (pairCount s v.mem) v.mem u.mem)) := by
  obtain ⟨z, y, path, state, p, cursor, effect, here⟩ := r.apply_pair ctx img wf pc setup fit
  change y.rip = if pairAction wire rows i = .reject then _ else _ at here
  split at here
  next reject =>
    simp only [iterationEvents, if_pos reject]
    exact ⟨y, path.relax (by decide), state, .inl ⟨reject, here⟩⟩
  next good =>
    have locals := field_locals ctx.mapping.toCountRights ctx.output effect (action_bounds _ _ _)
    have held := p.frame.previous setup.prior
    have previous : PreviousKey s y.mem off wire (recordAt rows i) :=
      ⟨locals.ptr.trans held.ptr, held.nonzero, locals.width.trans held.width, held.fit⟩
    have count : pairCount s y.mem = pairCount s v.mem := by
      unfold pairCount localRead
      exact congrArg BitVec.toNat (locals.count.trans
        ((p.frame.frame.locals.word (j := 16) (by decide)).trans setup.count))
    have pos : y.regs.get .r15 = BitVec.ofNat 64 i := by rw [cursor, setup.index, ← index]; simp
    obtain ⟨_, u, last, advanceEq, final, done, atRow, prevKey, num, flags, unchanged⟩ :=
      state.advance ctx.mapping.toCountRights ctx.table ctx.input ctx.output here
        (img.after ctx path).parent i pos setup.present (by rw [count]; exact setup.room) previous
    rw [count] at num
    have valid := (wf.record _ setup.present).2.1
    have span := r.table.bound
    have ptr : (u.regs.get .r15).toNat = nextIndex rows i := by
      rw [atRow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    have mask : localRead s u.mem 24 = localRead s v.mem 24 ||| (pairAction wire rows i).mask := by
      rw [flags, locals.flags]
      have same : localRead s z.mem 24 = localRead s v.mem 24 :=
        (p.frame.frame.locals.word (j := 24) (by decide)).trans setup.flags
      rw [same]; rfl
    have bytes := (p.frame.wireBytes.payload r.bytes).bytes
    rw [p.writes] at effect bytes
    simp only [iterationEvents, if_neg good]
    rw [← advanceEq]
    exact ⟨u, path.trans (.parent last), final, .inr ⟨good, ⟨done, ptr, num, prevKey, mask⟩,
      ⟨t.mem, y.mem, setup.unchanged, bytes, effect, unchanged⟩⟩⟩

end Discv5.ENRDecode.X86_64
