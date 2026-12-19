import ImportedProofs.Discv5OnHandshake.X86_64RecordPath

namespace Discv5.ENRDecode.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (fetch loaded)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Discv5.Imported.Secp256k1Verify.X86_64 (fullFamily)

set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

variable {base : Val} {layout : LinkLayout} {s t u v : Cpu} {a b : Authority}
  {xs ys : List Event} {n m : Nat}

variable {initial : Cpu} {point verify : Authority} {extent off : Nat} {wire : ByteArray}
  {es fs : List Observation}

private theorem copy_site (e : Edge) (mode : LinkLayout) :
    operation mode (BitVec.ofInt 64 (e.destinationOffset mode)) true = .copy := by
  cases e <;> cases mode <;> rfl

theorem Execution.physical
    (outside : ExternalPC base layout a (linkedSHA layout base) (linkedKeccak layout base)
      (returnPC initial))
    (path : Execution base layout a point verify (linkedSHA layout base) (linkedKeccak layout base)
      (shaRelocation layout) (keccakRelocation layout) initial extent off wire s es t) :
    FirstPath base layout initial s es.length t := by
  induction path with
  | parent path =>
    rw [List.length_map]
    exact FirstPath.wrapper outside path
  | clear path =>
    rw [List.length_append,List.length_map,List.length_map]
    exact (FirstPath.wrapper outside path.replay).append
      (.child (edge := .clear) outside rfl (clear_prefix path.entry) rfl (.clear path.complete))
  | @parse s t len trace path =>
    rw [List.length_append,List.length_map,List.length_map]
    have en : Rlp.X86_64.EntryState (parseRequest initial extent off wire)
        (parsePlace base layout initial) (parseCall base layout s) := path.entry.2.2.2.2
    exact (FirstPath.wrapper outside path.replay).append
      (.child (edge := .parse) outside rfl (parser_prefix en rfl)
        (op := .parse) (by cases layout <;> rfl) (.parse path.scheduled))
  | @load s t e n loads site path =>
    rw [List.length_append,List.length_map,List.length_map]
    exact (FirstPath.wrapper outside path.call).append
      (.child (edge := e) outside rfl (load_prefix path.entry) (op := .load)
        (by cases site <;> cases layout <;> rfl) (.load path.run))
  | @copy s t e src dst n events path =>
    rw [List.length_append,List.length_map,List.length_map]
    exact (FirstPath.wrapper outside path.call).append
      (.child (edge := e) outside rfl (is_move path.entry) (copy_site ..) (.copy path.run))
  | header path =>
    rw [List.length_append,List.length_map,List.length_map]
    exact (FirstPath.wrapper outside path.call).append
      (.child (edge := .header) outside rfl (header_prefix path.entry) (op := .header)
        (by cases layout <;> rfl) (.header path.completed))
  | hash path =>
    rw [List.length_append,List.length_map,List.length_map]
    exact (FirstPath.wrapper outside path.call).append
      (.child (edge := .digest) outside path.boundary.ip (hash_prefix path.run.entry) (op := .hash)
        (by cases layout <;> rfl) (.hash path.run))
  | point path =>
    rw [List.length_map,List.length_append]
    exact (FirstPath.wrapper outside (path.setup.append path.call)).append
      (.child (edge := .decompress) outside rfl (point_prefix path.execution) (op := .point)
        (by cases layout <;> rfl) (.point path.execution))
  | verify path =>
    rw [List.length_map,List.length_append]
    exact (FirstPath.wrapper outside (path.setup.append path.call)).append
      (.child (edge := .verify) outside rfl (verify_prefix path.run) (op := .verify)
        (by cases layout <;> rfl) (.verify path.run))
  | trans _ _ ih jh =>
    rw [List.length_append]
    exact ih.append jh

theorem Invocation.same_return {d : Deployment layout}
    (x y : Invocation d) (same : x.cpu = y.cpu)
    (left : x.Completed es t) (right : y.Completed fs u) :
    es.length = fs.length ∧ t = u := by
  have p := Execution.physical x.external left.path
  have q := Execution.physical y.external right.path
  have ret := right.atReturn
  rw [← same] at q ret
  exact p.unique q left.atReturn ret

end Discv5.ENRDecode.X86_64
