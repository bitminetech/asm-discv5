import ImportedProofs.Secp256k1Sign.InitState

namespace Discv5.Init

open EthLibIdentity.Cryptography.Secp256k1
open RecordBuild.Change (StateBytes tableByte)

set_option maxRecDepth 20000
set_option maxHeartbeats 1900000
attribute [local irreducible] Point.mul RecordBuild.build RecordBuild.reference reference

/-- Only the key and entropy are hidden in the configuration. -/
structure SameConfig (a b : Config) : Prop where
  seq : a.seq = b.seq
  now : a.now = b.now
  port : a.port = b.port
  family : a.family = b.family
  address : a.address = b.address
  bucket : a.bucketLimit = b.bucketLimit
  table : a.tableLimit = b.tableLimit
  subnet4 : a.subnet4 = b.subnet4
  subnet6 : a.subnet6 = b.subnet6
  lan : a.limitLan = b.limitLan

def Config.keyResult (a : Config) :=
  a.scalar.map fun d => (Point.mul d Point.generator).encodeCompressed

structure Public (a b : Config) : Prop extends SameConfig a b where
  status : (reference a).1 = (reference b).1
  key : a.keyResult = b.keyResult
  nodeId : (reference a).2.map Node.nodeId = (reference b).2.map Node.nodeId
  wire : (reference a).2.map Node.wire = (reference b).2.map Node.wire

variable {a b : Config} {d e : Fn}

theorem Public.refl (a : Config) : Public a a :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem SameConfig.writes (h : SameConfig a b) : a.writes = b.writes := by
  rw [Config.writes,Config.writes,h.family,h.address,h.port]

theorem Public.validity (h : Public a b) : a.scalar.isSome = b.scalar.isSome := by
  have key := h.key
  unfold Config.keyResult at key
  simpa only [Option.isSome_map] using congrArg Option.isSome key

theorem Public.key_bytes (h : Public a b) (left : a.scalar = some d) (right : b.scalar = some e) :
    (Point.mul d Point.generator).encodeCompressed = (Point.mul e Point.generator).encodeCompressed := by
  have key := h.key
  rw [Config.keyResult,Config.keyResult,left,right] at key
  exact Option.some.inj key

theorem Public.inputs (h : Public a b) (left : a.scalar = some d) (right : b.scalar = some e) :
    a.record d = b.record e := by
  simp only [Config.record,RecordBuild.initial,h.key_bytes left right,h.toSameConfig.writes,h.seq]

theorem Public.records (h : Public a b) (left : a.scalar = some d) (right : b.scalar = some e) :
    RecordBuild.reference (a.record d) a.key = RecordBuild.reference (b.record e) b.key := by
  have rc := h.status
  have wire := h.wire
  rw [link left,link right] at rc wire
  refine Prod.ext rc ?_
  dsimp only at wire
  cases l : (RecordBuild.reference (a.record d) a.key).2 <;>
    cases r : (RecordBuild.reference (b.record e) b.key).2 <;>
    rw [l,r] at wire <;> exact wire

def Visible (i : Nat) := 32 ≤ i ∧ (i < 112 ∨ 144 ≤ i)

theorem Public.fields (h : Public a b) (left : a.scalar = some d) (right : b.scalar = some e)
    {wire : ByteArray} (u : reference a = (0,some (start a d wire)))
    (v : reference b = (0,some (start b e wire))) (i : Nat) (visible : Visible i) :
    (start a d wire).fields i = (start b e wire).fields i := by
  have node := h.nodeId
  rw [u,v] at node
  have eq := Option.some.inj node
  have key : (start a d wire).publicKey = (start b e wire).publicKey := h.key_bytes left right
  have record : (start a d wire).record = (start b e wire).record := h.inputs left right
  have secret := visible.1
  have seed : ¬i < 112 → ¬i < 144 := by unfold Visible at visible; omega
  rw [Node.fields,Node.fields,key,eq,record,if_neg (by omega),if_neg (by omega : ¬i < 32)]
  by_cases prior : i < 112
  · rw [if_pos prior,if_pos prior]
  · rw [if_neg prior,if_neg prior,if_neg (seed prior),if_neg (seed prior)]
    simp only [start,h.now,h.bucket,h.table,h.subnet4,h.subnet6,h.lan]

theorem Public.bytes (h : Public a b) (left : a.scalar = some d) (right : b.scalar = some e)
    {wire : ByteArray} (u : reference a = (0,some (start a d wire)))
    (v : reference b = (0,some (start b e wire))) (i : Nat) (visible : Visible i) :
    (start a d wire).byte a i = (start b e wire).byte b i := by
  have table : (start a d wire).table a = (start b e wire).table b := by
    simp only [Node.table,start,h.key_bytes left right,h.toSameConfig.writes]
  have bytes : (start a d wire).wire = (start b e wire).wire := rfl
  simp only [Node.byte,Node.staged,bytes,RecordBuild.stateByte,table,tableByte,
    h.fields left right u v i visible]

def Agree (x y : StateBytes) :=
  ∀ i < stateSize, Visible i → x i = y i

/-- On success, only the private key and DRBG key can differ. On error the
    caller retains its original buffers, including any private bytes. -/
theorem Public.output (h : Public a b) {x y : StateBytes} (prior : Agree x y) :
    Agree (output a x) (output b y) := by
  by_cases failed : (reference a).1 ≠ 0
  · rw [rollback failed,rollback (h.status ▸ failed)]
    exact prior
  have success : (reference a).1 = 0 := not_ne_iff.mp failed
  have ok : (reference b).1 = 0 := h.status.symm.trans success
  rcases outcomes a with ⟨bad,_⟩ | ⟨d,left,bad | bad | ⟨wire,u,_⟩⟩ <;>
    try rw [bad] at success; contradiction
  rcases outcomes b with ⟨bad,_⟩ | ⟨e,right,bad | bad | ⟨other,v,_⟩⟩ <;>
    try rw [bad] at ok; contradiction
  have same := h.wire
  rw [u,v] at same
  have w : wire = other := Option.some.inj same
  subst other
  rw [committed u x |>.1,committed v y |>.1]
  exact fun i _ hi => h.bytes left right u v i hi

end Discv5.Init
