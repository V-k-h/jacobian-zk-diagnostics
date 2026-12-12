#!/bin/bash
#SBATCH --account=<allocation>
#SBATCH --job-name=picus-item9
#SBATCH --array=0-1
#SBATCH --cpus-per-task=2
#SBATCH --mem=64G
#SBATCH --time=04:40:00
#SBATCH --output=logs/%x-%A_%a.out
# Upstream Picus (138b151, cvc5 1.3.1) on advisory item 9 with a 4-hour budget:
# task 0 = vulnerable release (gnark v0.14.0), task 1 = patched release (v0.16.2).
set -e
B=${SCRATCH:?}/zk-picus-item9; T=$B/tools
module load python/3.11
export PATH=$T/racket-9.2/bin:$T/bin:$PATH PLTUSERHOME=$T/plt-user
export TMPDIR=${SLURM_TMPDIR:-/tmp}
EXPORTS=(item9-honest item9-patched-honest)
E=${EXPORTS[$SLURM_ARRAY_TASK_ID]}
echo "host $(hostname) start $(date -Is) export $E"
python3 $B/picus_advisory.py $T/picus-upstream 14400 none $B/exports/$E.json > $B/results/$E-4h.jsonl
echo "done $(date -Is)"
cat $B/results/$E-4h.jsonl
